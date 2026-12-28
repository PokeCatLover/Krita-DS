// Krita DS - unofficial, not based on Krita's source code
#include <nds.h>
#include <fat.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "kritads.h"

#define SW 256   // screen
#define SH 192
#define W 512    // board
#define H 384
#define N (W * H)
#define NL 4
#define WHITE (RGB15(31,31,31) | BIT(15))

enum { PEN, PENCIL, CRAYON, MARKER, ERASER, SPRAY, BUCKET, PICKER, TEXT, LINE, RECT, ELLIPSE, PIXEL, NB };
#define ISSHAPE(b) ((b) >= LINE && (b) <= ELLIPSE)
static const char *brushes[] = {"Pen", "Pencil", "Crayon", "Highlighter", "Eraser", "Airbrush", "Bucket", "Eyedropper", "Text", "Line", "Rectangle", "Ellipse", "Pixel"};
static const char *colorNames[] = {"Black", "Red", "Blue", "Green", "Yellow", "Pink", "Orange", "Purple"};
static const u16 colors[] = {
    RGB15(0,0,0), RGB15(28,3,3), RGB15(3,8,28), RGB15(3,22,6),
    RGB15(31,29,0), RGB15(31,10,22), RGB15(31,17,0), RGB15(18,4,26)
};

static u16 layer[NL][N];   // 0 = transparent
static u8 mask[N], visible[NL];
static int cw = W, ch = H, sizeId = 2;   // current board size
// ids 0..2 match older files
#define NSIZES 6
static const int sizeW[NSIZES] = {128, 256, 512, 272, 32, 384};
static const int sizeH[NSIZES] = {96, 192, 384, 384, 32, 384};
static const int sizeZoom[NSIZES] = {128, 256, 640, 512, 48, 512};   // fits the screen
static const char *sizeName[NSIZES] = {"Small  128x96", "DS screen  256x192", "Double  512x384",
                                       "A4 vertical  272x384", "DS icon  32x32", "Square  384x384"};
static void setSize(int id) {
    sizeId = id;
    cw = sizeW[id];
    ch = sizeH[id];
}
static u16 *vram;
// song.mp3 converted by the build: 8-bit mono, 11025 Hz
extern const u8 song_bin[], song_bin_end[];
static int songId = -1;
static void toggleSong(void) {
    if (songId >= 0) { soundKill(songId); songId = -1; return; }
    u32 len = (song_bin_end - song_bin) & ~3;
    DC_FlushRange(song_bin, len);
    songId = soundPlaySample(song_bin, SoundFormat_8Bit, len, 11025, 80, 64, true, 0);
}
static bool stab;
static int sym;   // 0 off, 1 vertical axis, 2 horizontal, 3 both
static bool swapped;   // true: icons on the touch screen
static PrintConsole *con;   // its font is used by the text tool
static u16 ink = 0;           // current color
static bool picked;
static int bg, brush, color, size = 2, cur, opacity = 16, zoom = 256, ox, oy, step = 16;
static bool sdOk;

// color seen at pixel i, looking from layer "top" downwards
static u16 seen(int i, int top) {
    for (int l = top; l >= 0; l--)
        if (visible[l] && layer[l][i]) return layer[l][i];
    return WHITE;
}
static void refresh(int i) {   // outside the board shows the border
    vram[i] = (i % W < cw && i / W < ch) ? seen(i, NL - 1) : 0;
}
static void refreshAll(void) { for (int i = 0; i < N; i++) refresh(i); }

static u16 mix(u16 d, u16 s, int a) {
    int r = ((d & 31) * (16 - a) + (s & 31) * a) / 16;
    int g = (((d >> 5) & 31) * (16 - a) + ((s >> 5) & 31) * a) / 16;
    int b = (((d >> 10) & 31) * (16 - a) + ((s >> 10) & 31) * a) / 16;
    return RGB15(r, g, b);
}
static u16 multiply(u16 d, u16 s) {
    int r = (d & 31) * (((s & 31) + 31) / 2) / 31;
    int g = ((d >> 5) & 31) * ((((s >> 5) & 31) + 31) / 2) / 31;
    int b = ((d >> 10) & 31) * ((((s >> 10) & 31) + 31) / 2) / 31;
    return RGB15(r, g, b);
}
static int paper(int x, int y) {
    u32 n = x * 374761393u + y * 668265263u;
    n = (n ^ (n >> 13)) * 1274126177u;
    return n >> 28;
}

// undo history in 32x32 tiles (ring buffer)
#define POOL 256
#define TILES (W / 32 * (H / 32))
typedef struct { u32 step; u16 tile, layer, px[1024]; } Rec;
static Rec hist[POOL];
static int hBase, hUndo, hTotal;
static u32 step_id, saved[NL][TILES];
#define REC(k) hist[(hBase + (k)) % POOL]

static void keep(int l, int i) {   // call before changing pixel i
    int tx = (i % W) / 32, ty = (i / W) / 32, t = ty * (W / 32) + tx;
    if (saved[l][t] == step_id) return;
    saved[l][t] = step_id;
    if (hUndo == POOL) {           // drop the whole oldest step
        u32 old = REC(0).step;
        while (hUndo && REC(0).step == old) { hBase = (hBase + 1) % POOL; hUndo--; }
    }
    Rec *r = &REC(hUndo);
    r->step = step_id; r->tile = t; r->layer = l;
    for (int y = 0; y < 32; y++)
        memcpy(&r->px[y * 32], &layer[l][(ty * 32 + y) * W + tx * 32], 64);
    hTotal = ++hUndo;              // a new change discards redo
}
static void swapRec(Rec *r) {
    int tx = r->tile % (W / 32), ty = r->tile / (W / 32);
    for (int y = 0; y < 32; y++) for (int x = 0; x < 32; x++) {
        int i = (ty * 32 + y) * W + tx * 32 + x;
        u16 t = layer[r->layer][i];
        layer[r->layer][i] = r->px[y * 32 + x];
        r->px[y * 32 + x] = t;
        refresh(i);
    }
}
static void undo(void) {
    if (!hUndo) return;
    u32 n = REC(hUndo - 1).step;
    while (hUndo && REC(hUndo - 1).step == n) swapRec(&REC(--hUndo));
}
static void redo(void) {
    if (hUndo == hTotal) return;
    u32 n = REC(hUndo).step;
    while (hUndo < hTotal && REC(hUndo).step == n) swapRec(&REC(hUndo++));
}

static void spray1(int cx, int cy) {
    int r = size * 4;
    for (int n = 0; n < size * 4; n++) {
        int x = rand() % (2 * r + 1) - r, y = rand() % (2 * r + 1) - r;
        int px = cx + x, py = cy + y;
        if (x * x + y * y > r * r || px < 0 || px >= cw || py < 0 || py >= ch) continue;
        int i = py * W + px;
        keep(cur, i);
        layer[cur][i] = mix(seen(i, cur), ink, 10) | BIT(15);
        refresh(i);
    }
}

static void spray(int cx, int cy) {
    spray1(cx, cy);
    if (sym & 1) spray1(cw - 1 - cx, cy);
    if (sym & 2) spray1(cx, ch - 1 - cy);
    if (sym == 3) spray1(cw - 1 - cx, ch - 1 - cy);
}
#define MAXS 32768
static int stack[MAXS];
static bool match(int i, u16 target) { return !mask[i] && seen(i, cur) == target; }
static void bucket(int x, int y) {
    int top = 0;
    u16 target = seen(y * W + x, cur);
    memset(mask, 0, sizeof(mask));
    stack[top++] = y * W + x;
    while (top) {
        int i = stack[--top];
        if (!match(i, target)) continue;
        int row = i / W * W, l = i;
        while (l > row && match(l - 1, target)) l--;
        bool up = false, down = false;
        for (int p = l; p < row + cw && match(p, target); p++) {
            mask[p] = 1;
            keep(cur, p);
            layer[cur][p] = mix(target, ink, opacity) | BIT(15);
            refresh(p);
            if (p >= W) {
                bool m = match(p - W, target);
                if (m && !up && top < MAXS) stack[top++] = p - W;
                up = m;
            }
            if (p / W < ch - 1) {
                bool m = match(p + W, target);
                if (m && !down && top < MAXS) stack[top++] = p + W;
                down = m;
            }
        }
    }
}

// saves what is on screen as a 24-bit BMP
static bool exportBMP(int slot) {
    char path[32];
    sprintf(path, "/kritads%d.bmp", slot + 1);
    FILE *f = fopen(path, "wb");
    if (!f) return false;
    u8 h[54] = {'B', 'M'}, row[W * 3];
    u32 bytes = 54 + cw * ch * 3;
    memcpy(h + 2, &bytes, 4);
    h[10] = 54; h[14] = 40; h[18] = cw & 255; h[19] = cw >> 8; h[22] = ch & 255; h[23] = ch >> 8; h[26] = 1; h[28] = 24;
    bool ok = fwrite(h, 1, 54, f) == 54;
    for (int y = ch - 1; y >= 0 && ok; y--) {
        for (int x = 0; x < cw; x++) {
            u16 c = seen(y * W + x, NL - 1);
            row[x * 3] = ((c >> 10) & 31) * 255 / 31;
            row[x * 3 + 1] = ((c >> 5) & 31) * 255 / 31;
            row[x * 3 + 2] = (c & 31) * 255 / 31;
        }
        ok = fwrite(row, 1, cw * 3, f) == (size_t)(cw * 3);
    }
    return fclose(f) == 0 && ok;
}

static void stamp1(int cx, int cy) {
    if (brush == PIXEL) {                 // solid square, 1 to 4 pixels
        int n = size > 4 ? 4 : size;
        for (int y = 0; y < n; y++) for (int x = 0; x < n; x++) {
            int px = cx - (n - 1) / 2 + x, py = cy - (n - 1) / 2 + y;
            if (px < 0 || px >= cw || py < 0 || py >= ch) continue;
            int i = py * W + px;
            if (opacity < 16 && mask[i]) continue;
            u16 c = mix(seen(i, cur), ink, opacity) | BIT(15);
            mask[i] = 1;
            keep(cur, i);
            layer[cur][i] = c;
            refresh(i);
        }
        return;
    }
    int rx = size, ry = size;
    if (brush == PENCIL) rx = ry = size / 2;
    if (brush == CRAYON) rx = ry = size + 2;
    if (brush == MARKER) ry = size * 2 + 2;
    if (brush == ERASER) rx = ry = size * 2;
    for (int y = -ry; y <= ry; y++) for (int x = -rx; x <= rx; x++) {
        int px = cx + x, py = cy + y;
        if (px < 0 || px >= cw || py < 0 || py >= ch) continue;
        if (brush != MARKER && x * x + y * y > rx * rx + rx) continue;
        int i = py * W + px;
        u16 *p = &layer[cur][i];
        if (brush == ERASER) { if (*p) { keep(cur, i); *p = 0; refresh(i); } continue; }
        if ((opacity < 16 || brush == MARKER) && mask[i]) continue;   // once per stroke
        u16 old = seen(i, cur), c;
        if (brush == PEN) c = ink;
        else if (brush == PENCIL) { if (rand() % 3) continue; c = mix(old, ink, 9); }
        else if (brush == CRAYON) { if (paper(px, py) <= 5) continue; c = mix(old, ink, 13); }
        else c = multiply(old, ink);
        mask[i] = 1;
        keep(cur, i);
        *p = mix(old, c, opacity) | BIT(15);
        refresh(i);
    }
}
static void stamp(int cx, int cy) {
    stamp1(cx, cy);
    if (sym & 1) stamp1(cw - 1 - cx, cy);
    if (sym & 2) stamp1(cx, ch - 1 - cy);
    if (sym == 3) stamp1(cw - 1 - cx, ch - 1 - cy);
}
static void stroke(int x0, int y0, int x1, int y1) {
    int dx = x1 - x0, dy = y1 - y0;
    int n = abs(dx) > abs(dy) ? abs(dx) : abs(dy);
    int gap = brush == PIXEL ? 1 : 1 + size / 6;
    for (int i = gap; i < n; i += gap) stamp(x0 + dx * i / n, y0 + dy * i / n);
    if (n) stamp(x1, y1);
}

static void view(void) {
    int vw = SW * zoom / 256, vh = SH * zoom / 256;   // board area on screen
    if (vw >= cw) ox = (cw - vw) / 2;                   // centered, with border
    else ox = ox < 0 ? 0 : ox > cw - vw ? cw - vw : ox;
    if (vh >= ch) oy = (ch - vh) / 2;
    else oy = oy < 0 ? 0 : oy > ch - vh ? ch - vh : oy;
    bgSetScale(bg, zoom, zoom);
    bgSetScroll(bg, ox, oy);
    bgUpdate();
}
static const char *zoomName(void) {
    static char name[8];
    sprintf(name, "%d%%", 25600 / zoom);
    return name;
}

// simple menu: returns the chosen item, or -1 with B
static int menu(const char *title, const char *const *items, int n) {
    int s = 0;
    while (pmMainLoop()) {
        consoleClear();
        iprintf("\n\x1b[33m  %s\n\x1b[33m ------------------------------\n\x1b[39m\n", title);
        for (int i = 0; i < n; i++) iprintf("  %c %s\n\n", i == s ? '>' : ' ', items[i]);
        iprintf("\n  A: ok   B: back\n");
        iprintf("\n Note: this is not an official\n port and is not based on\n Krita's source code.\n");
        int k = 0;
        while (!k && pmMainLoop()) { swiWaitForVBlank(); scanKeys(); k = keysDown(); }
        if (k & KEY_UP) s = (s + n - 1) % n;
        if (k & KEY_DOWN) s = (s + 1) % n;
        if (k & KEY_A) return s;
        if (k & KEY_B) return -1;
    }
    return -1;
}
static void message(const char *text) {
    const char *ok[] = {"OK"};
    menu(text, ok, 1);
}

static bool exists(int slot, char *path) {
    sprintf(path, "/kritads%d.kds", slot + 1);
    FILE *f = fopen(path, "rb");
    if (f) fclose(f);
    return f != NULL;
}
static int pickSlot(const char *title) {
    char names[4][24], path[32];
    const char *items[4];
    for (int i = 0; i < 4; i++) {
        sprintf(names[i], "File %d %s", i + 1, exists(i, path) ? "(saved)" : "(empty)");
        items[i] = names[i];
    }
    return menu(title, items, 4);
}
static bool fileIO(int slot, bool save) {
    char path[32];
    exists(slot, path);
    FILE *f = fopen(path, save ? "wb" : "rb");
    if (!f) return false;
    size_t a, b, n = NL;
    if (save) {
        a = fwrite(visible, 1, n, f);
        b = fwrite(layer, 1, n * sizeof(layer[0]), f);
        u8 id = sizeId;
        if (fwrite(&id, 1, 1, f) != 1) b = 0;
    } else {
        fseek(f, 0, SEEK_END);
        if (ftell(f) == (long)(3 + 3 * sizeof(layer[0]))) n = 3;   // old 3-layer file
        rewind(f);
        memset(layer, 0, sizeof(layer));
        memset(visible, 1, NL);
        a = fread(visible, 1, n, f);
        b = fread(layer, 1, n * sizeof(layer[0]), f);
        u8 id = 2;
        if (fread(&id, 1, 1, f) != 1 || id >= NSIZES) id = 2;   // older files
        setSize(id);
    }
    bool ok = a == n && b == n * sizeof(layer[0]);
    return fclose(f) == 0 && ok;
}
static void blank(void) {
    memset(layer, 0, sizeof(layer));
    memset(visible, 1, NL);
}

// 24x24 icons, one bit per pixel. Tools first, then the screen icons.
// From Krita (see README for credits); the highlighter one is our own.
enum { I_LAYER = NB, I_HIDDEN, I_UNDO, I_REDO, I_SAVE, I_SIZE, I_OPACITY, I_WHEEL, I_STAB, I_SYMV, I_SYMH, NICONS };
static const u32 icons[NICONS][24] = {
    {0x000000,0x000000,0x000000,0x000000,0x000000,0x007E00,0x00FF00,0x01FF80,0x03FFC0,0x07FFE0,0x07FFE0,0x07FFE0,0x07FFE0,0x07FFE0,0x07FFE0,0x03FFC0,0x01FF80,0x00FF00,0x007E00,0x000000,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x000000,0x000000,0x3030F8,0x3871F8,0x1871F8,0x1879F8,0x1879F8,0x1CFBF8,0x0CDBF8,0x0CDBF8,0x0FDFF8,0x079EF8,0x079EF8,0x078EF8,0x078EF8,0x030CF8,0x000000,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x7E0000,0x7F0000,0x7F8000,0x7F8000,0x7FC000,0x3FC000,0x3FC000,0x1F0000,0x0E7000,0x06F000,0x01E000,0x018F80,0x00BFC0,0x003FE0,0x003FE0,0x003FE0,0x003FE0,0x003FF0,0x003FF0,0x001FF8,0x000FFC,0x0001F8,0x000000},
    {0x000000,0x000000,0x000000,0x002000,0x007000,0x00F800,0x01F800,0x03FC00,0x07FE00,0x0FFF00,0x1FFF00,0x3FFF80,0x1FFFC0,0x07FFA0,0x03FF60,0x01FEF0,0x00FDF0,0x003BF0,0x0017F8,0x000FF8,0x000000,0x1FFFF8,0x1FFFF8,0x000000},
    {0x000000,0x000000,0x000000,0x006000,0x00F000,0x01F800,0x03FC00,0x07FE00,0x0FFF00,0x1FFF80,0x1FFF80,0x0FFF00,0x07FE70,0x03FCF8,0x01F9FC,0x00F3F8,0x0067F0,0x000FE0,0x000FC0,0x0FFF80,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x000000,0x0001C0,0x07B1C0,0x0FF1C0,0x0FC300,0x0FC300,0x0FC030,0x078030,0x003180,0x0033C0,0x0183C0,0x03C180,0x03C000,0x018000,0x000700,0x000700,0x000700,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x000000,0x000080,0x0001C0,0x000380,0x000780,0x000FC0,0x001CE0,0x003870,0x007038,0x00E01C,0x01C00E,0x03FFFE,0x07FFFC,0x0FFFF8,0x00FFF0,0x107FE0,0x303FC0,0x381F80,0x380F00,0x380600,0x100000,0x000000,0x000000},
    {0x000000,0x020000,0x060000,0x0F0800,0x1F9C00,0x3FFC00,0x7FFE00,0x3FFC00,0x1FF800,0x0FF800,0x07FC00,0x0FCE00,0x1FE700,0x1F7380,0x0E39C0,0x041CE0,0x000FF0,0x0007F8,0x0003FC,0x0001FC,0x0000FC,0x00007C,0x00000C,0x000000},
    {0x000000,0x000300,0x200780,0x600780,0x6000C0,0x6000E0,0x6001F0,0x6003F0,0x2007F8,0x201FCC,0x303F8E,0x11FE0E,0x18FC0C,0x187000,0x0C7000,0x062000,0x030000,0x038000,0x00C000,0x007000,0x001F80,0x0003FC,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x180000,0x3C0000,0x1E0000,0x0F0000,0x078000,0x03C000,0x01E000,0x00F000,0x007800,0x003C00,0x001E00,0x000F00,0x000780,0x0003C0,0x0001E0,0x0000F0,0x000078,0x000038,0x000010,0x000000,0x000000},
    {0x000000,0x7FFFFE,0x7FFFFE,0x7FFFFE,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x7FFFFE,0x7FFFFE,0x7FFFFE,0x000000},
    {0x000000,0x007E00,0x03FFC0,0x07FFE0,0x0F81F0,0x1E0078,0x3C003C,0x38001C,0x38001C,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x38001C,0x38001C,0x3C003C,0x1E0078,0x0F81F0,0x07FFE0,0x03FFC0,0x007E00,0x000000},
    {0x000000,0x000000,0x3E0000,0x3E0000,0x3E0000,0x3E0000,0x3E0000,0x01F000,0x01F000,0x01F000,0x01F000,0x01F000,0x000F80,0x000F80,0x000F80,0x000F80,0x000F80,0x00007C,0x00007C,0x00007C,0x00007C,0x00007C,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x1FFFC0,0x1FFF80,0x180000,0x180018,0x180038,0x180078,0x1801F0,0x1803C0,0x180780,0x180F00,0x180C00,0x183000,0x183000,0x0F00C0,0x0700C0,0x0300C0,0x01FFC0,0x00FFC0,0x000000,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x000000,0x0BFFF0,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0BFFF0,0x080000,0x0FFFF0,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x000200,0x000300,0x000380,0x007FC0,0x00FFC0,0x01C380,0x038300,0x070200,0x060000,0x060000,0x060000,0x060000,0x070000,0x038000,0x01C000,0x00FC00,0x007C00,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x004000,0x00C000,0x01C000,0x03FE00,0x03FF00,0x01C380,0x00C1C0,0x0040E0,0x000060,0x000060,0x000060,0x000060,0x0000E0,0x0001C0,0x000380,0x003F00,0x003E00,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x000000,0x01FFF0,0x02E110,0x04E110,0x08E110,0x08E110,0x08FF10,0x080010,0x080010,0x09FF90,0x090090,0x090090,0x090090,0x090090,0x090090,0x090090,0x0FFFF0,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x001FF8,0x001004,0x001404,0x061204,0x0E1304,0x0F11C4,0x1F90E4,0x1F9064,0x001004,0x001FFC,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000FF8,0x000FF8,0x020FF8,0x070FF8,0x070FF8,0x0F8FF8,0x0F8FF8,0x000FF8,0x000FF8,0x000FF8,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000},
    {0x000000,0x007F00,0x03FFC0,0x07FFE0,0x0FC1F0,0x1FC3F8,0x3DE3BC,0x38E79C,0x38771E,0x707E0E,0x707E0E,0x7FFFFE,0x7FFFFE,0x707E0E,0x707E0E,0x38771C,0x38E79C,0x3DE3BC,0x1FC3F8,0x0FC1F0,0x07FFE0,0x03FFC0,0x007E00,0x000000},
    {0x000000,0x000000,0x000000,0x0003F0,0x0E0078,0x1F0038,0x1F0038,0x1F0078,0x0E0070,0x0000F0,0x0E01E0,0x1F03C0,0x1F0780,0x1F0700,0x0E0F00,0x000E00,0x0E1C00,0x1F1C00,0x1F1C00,0x1F1E00,0x0E0FF0,0x000180,0x000000,0x000000},
    {0x000000,0x000000,0x000004,0x00003C,0x0000FC,0x0003FC,0x000FFC,0x007FFC,0x01FFFC,0x07FFFC,0x1FFFFC,0x000000,0x000000,0x1FFFFC,0x07FFFC,0x01FFFC,0x003FFC,0x000FFC,0x0003FC,0x0000FC,0x00003C,0x000004,0x000000,0x000000},
    {0x000000,0x000000,0x000000,0x002400,0x002400,0x006600,0x006600,0x00E700,0x00E700,0x00E700,0x01E780,0x01E780,0x03E7C0,0x03E7C0,0x07E7E0,0x07E7E0,0x0FE7F0,0x0FE7F0,0x0FE7F0,0x1FE7F8,0x1FE7F8,0x3FE7FC,0x000000,0x000000}
};
#define ICON_TILE 512
#define SOLID (ICON_TILE + NICONS * 9)
static void loadIcons(void) {
    for (int n = 0; n < NICONS; n++)
        for (int t = 0; t < 9; t++) for (int y = 0; y < 8; y++) {
            u32 bits = icons[n][t / 3 * 8 + y] >> (t % 3 * 8);
            u16 *g = con->fontBgGfx + (ICON_TILE + n * 9 + t) * 16 + y * 2;
            for (int h = 0; h < 2; h++) {
                u16 v = 0;
                for (int x = 0; x < 4; x++) if (bits & (1 << (h * 4 + x))) v |= 15 << (x * 4);
                g[h] = v;
            }
        }
    for (int i = 0; i < 16; i++) con->fontBgGfx[SOLID * 16 + i] = 0xEEEE;
}
static void drawIcon(int n, int col, int row, bool on) {   // on = orange
    for (int t = 0; t < 9; t++)
        con->fontBgMap[(row + t / 3) * 32 + col + t % 3] = (ICON_TILE + n * 9 + t) | ((on ? 3 : 15) << 12);
}
static void at(int col, int row) { iprintf("\x1b[%d;%dH", row, col); }

static void hud(void) {
    consoleClear();
    if (keysHeld() & KEY_SELECT) {   // help only while SELECT is held
        at(2, 4);  iprintf("L/R        tool");
        at(2, 6);  iprintf("A/B        size");
        at(2, 8);  iprintf("Up/Down    zoom");
        at(2, 10); iprintf("X          layer");
        at(2, 11); iprintf("Y          colors");
        at(2, 14); iprintf("\x1b[33mWith SELECT\x1b[39m");
        at(2, 16); iprintf("Pad        move");
        at(2, 17); iprintf("X          show/hide");
        at(2, 18); iprintf("Y          clear layer");
        at(2, 19); iprintf("START      export");
        at(2, 20); iprintf("A/B        opacity %d%%", opacity * 100 / 16);
        at(2, 21); iprintf("L          stabilizer");
        at(2, 22); iprintf("R          symmetry");
        return;
    }
    at(12, 10); iprintf("%d", size);
    at(22, 10); iprintf("%d%%", opacity * 100 / 16);
    for (int l = 0; l < NL; l++) { at(3 + l * 6, 16); iprintf("%d%s", l + 1, visible[l] ? "" : " off"); }
    at(26, 14); iprintf("%s", zoomName());

    for (int n = 0; n < LINE; n++) drawIcon(n, 2 + n * 3, 3, n == brush);
    for (int n = LINE; n < NB; n++) drawIcon(n, 2 + (n - LINE) * 3, 6, n == brush);
    drawIcon(I_STAB, 17, 6, stab);
    drawIcon(sym == 2 ? I_SYMH : I_SYMV, 23, 6, sym != 0);
    if (sym == 3) { at(27, 7); iprintf("x2"); }
    BG_PALETTE_SUB[14 * 16 + 14] = ink;
    for (int y = 0; y < 3; y++) for (int x = 0; x < 3; x++)
        con->fontBgMap[(9 + y) * 32 + 2 + x] = SOLID | (14 << 12);
    drawIcon(I_WHEEL, 5, 9, false);
    drawIcon(I_SIZE, 9, 9, false);
    drawIcon(I_OPACITY, 19, 9, false);
    for (int l = 0; l < NL; l++) drawIcon(visible[l] ? I_LAYER : I_HIDDEN, 2 + l * 6, 13, l == cur);
    drawIcon(I_UNDO, 4, 19, false);
    drawIcon(I_REDO, 14, 19, false);
    drawIcon(I_SAVE, 24, 19, false);
}

// small toolbar over the drawing: 16x16 sprites
#define BAR 17   // 11 on the left, 5 on top, 1 "show" button
#define NLEFT 11
static const int leftBar[NLEFT] = {PEN, PENCIL, CRAYON, MARKER, ERASER, SPRAY, PIXEL, BUCKET, PICKER, -1, -2};
static u16 *barGfx[BAR];
static bool barOn = true;

static void barIcon(int slot, int icon) {   // icon < 0: -1 color, -2 close, -3 show
    u16 *g = barGfx[slot];
    for (int y = 0; y < 16; y++) for (int x = 0; x < 16; x++) {
        bool edge = x == 0 || y == 0 || x == 15 || y == 15, on = false;
        if (icon >= 0) {
            int a = x * 3 / 2, b = y * 3 / 2;
            on = ((icons[icon][b] | icons[icon][b + 1]) >> a) & 3;
        } else if (icon == -2) on = x > 3 && x < 12 && (abs(x - y) <= 1 || abs(x + y - 15) <= 1);
        else if (icon == -3) on = x > 2 && x < 13 && (y == 4 || y == 8 || y == 12);
        int v = on ? 1 : 2;
        if (icon == -1) v = edge ? 1 : 3;
        int t = (y / 8) * 2 + x / 8, i = t * 16 + (y % 8) * 2 + (x % 8) / 4, sh = (x % 4) * 4;
        g[i] = (g[i] & ~(15 << sh)) | (v << sh);
    }
}
static void barInit(void) {
    vramSetBankE(VRAM_E_MAIN_SPRITE);
    oamInit(&oamMain, SpriteMapping_1D_32, false);
    for (int i = 0; i < BAR; i++)
        barGfx[i] = oamAllocateGfx(&oamMain, SpriteSize_16x16, SpriteColorFormat_16Color);
    SPRITE_PALETTE[1] = RGB15(25,25,25);
    SPRITE_PALETTE[2] = RGB15(9,9,9);
    SPRITE_PALETTE[17] = RGB15(31,31,31);   // selected tool: white on blue
    SPRITE_PALETTE[18] = RGB15(8,16,26);
}
static void barShow(bool visibleNow) {
    if (visibleNow) {
        SPRITE_PALETTE[3] = ink;
        for (int i = 0; i < NLEFT; i++) barIcon(i, leftBar[i]);
        const int top[5] = {I_SIZE, I_OPACITY, I_UNDO, I_REDO, visible[cur] ? I_LAYER : I_HIDDEN};
        for (int i = 0; i < 5; i++) barIcon(NLEFT + i, top[i]);
        barIcon(BAR - 1, -3);
    }
    for (int i = 0; i < BAR; i++) {
        bool show = i == BAR - 1 ? !barOn : barOn;
        bool left = i < NLEFT;
        int x = i == BAR - 1 ? 0 : left ? 0 : 18 + (i - NLEFT) * 17;
        int y = left ? i * 17 : 0;
        bool sel = left && leftBar[i] == brush;
        oamSet(&oamMain, i, x, y, 0, sel, SpriteSize_16x16, SpriteColorFormat_16Color,
               barGfx[i], -1, false, !(visibleNow && show), false, false, false);
    }
    oamUpdate(&oamMain);
}
static bool onBar(int x, int y) {
    if (!barOn) return x < 17 && y < 17;
    return (x < 17 && y < NLEFT * 17) || (y < 17 && x < 18 + 5 * 17);
}

// 256-color wheel (RGB 3-3-2), computed on the fly
static u16 rgb332(int r, int g, int b) {
    r = (r * 7 + 15) / 31; g = (g * 7 + 15) / 31; b = (b * 3 + 15) / 31;
    return RGB15(r * 31 / 7, g * 31 / 7, b * 31 / 3);
}
static u16 wheelAt(int x, int y) {
    if (x < 24) { int v = y * 31 / (SH - 1); return RGB15(v, v, v) | BIT(15); }  // grays
    int dx = x - 140, dy = y - 96, d = sqrt32(dx * dx + dy * dy);
    if (d > 92) return 0;
    int sum = abs(dx) + abs(dy), t = sum ? dy * 256 / sum : 0;
    int angle = dx >= 0 ? (dy >= 0 ? t : 1024 + t) : 512 - t;
    int h = angle * 6, f = (h % 1024) * 31 / 1023, c[3];
    int sector = (h / 1024) % 6;
    int up = f, down = 31 - f;
    c[0] = sector == 0 || sector == 5 ? 31 : sector == 1 ? down : sector == 4 ? up : 0;
    c[1] = sector == 1 || sector == 2 ? 31 : sector == 0 ? up : sector == 3 ? down : 0;
    c[2] = sector == 3 || sector == 4 ? 31 : sector == 2 ? up : sector == 5 ? down : 0;
    for (int i = 0; i < 3; i++) c[i] = 31 - (31 - c[i]) * d / 92;
    return rgb332(c[0], c[1], c[2]) | BIT(15);
}
// wheel pixel, or the background around it
static void wheelPixel(int x, int y) {
    u16 c = wheelAt(x, y);
    vram[y * W + x] = c ? c : (RGB15(24,24,24) | BIT(15));
}
// black and white ring around (cx,cy); erase restores the wheel
static void cursor(int cx, int cy, bool erase) {
    for (int y = -7; y <= 7; y++) for (int x = -7; x <= 7; x++) {
        int d = x * x + y * y, px = cx + x, py = cy + y;
        if (d < 16 || d > 49 || px < 0 || px >= SW || py < 0 || py >= SH) continue;
        if (erase) wheelPixel(px, py);
        else vram[py * W + px] = (d < 30 ? RGB15(31,31,31) : RGB15(0,0,0)) | BIT(15);
    }
}

static void wheel(void) {
    barShow(false);
    lcdMainOnBottom();
    int z = zoom, x0 = ox, y0 = oy;
    zoom = 256; ox = oy = 0; bgSetScale(bg, 256, 256); bgSetScroll(bg, 0, 0); bgUpdate();
    for (int y = 0; y < SH; y++) for (int x = 0; x < SW; x++) {
        u16 c = wheelAt(x, y);
        vram[y * W + x] = c ? c : (RGB15(24,24,24) | BIT(15));
    }
    consoleClear();
    iprintf("\n\x1b[33m  COLOR WHEEL\n\x1b[33m ------------------------------\n\x1b[39m\n  Drag to aim, lift to pick\n  B: back\n");
    int frames = 0, mx = -1, my = -1;
    u16 chosen = 0;
    while (pmMainLoop()) {
        swiWaitForVBlank();
        scanKeys();
        if (keysDown() & KEY_B) break;
        if (keysHeld() & KEY_TOUCH) {
            if (++frames < 2) continue;   // the first reading can be wrong
            touchPosition p;
            touchRead(&p);
            u16 c = wheelAt(p.px, p.py);
            if (!c || (p.px == mx && p.py == my)) continue;
            if (mx >= 0) cursor(mx, my, true);
            mx = p.px; my = p.py; chosen = c;
            cursor(mx, my, false);
            for (int y = 0; y < 24; y++) for (int x = 232; x < SW; x++)
                vram[y * W + x] = chosen;   // preview
        } else {
            if (chosen) { ink = chosen & 0x7FFF; picked = true; break; }
            frames = 0;
        }
    }
    while ((keysHeld() & KEY_TOUCH) && pmMainLoop()) { swiWaitForVBlank(); scanKeys(); }
    zoom = z; ox = x0; oy = y0; view();
    refreshAll();
    if (swapped) lcdMainOnTop();
}

// is pixel (x,y) of character c set in the console font?
static bool glyph(char c, int x, int y) {
    const u16 *g = con->fontBgGfx + (c - con->font.asciiOffset) * 16;
    return (g[y * 2 + x / 4] >> (4 * (x & 3))) & 15;
}

#define KEYS "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789.,!?"
static void typeText(char *text, int max) {
    barShow(false);
    int z = zoom, x0 = ox, y0 = oy, len = 0;
    bool lower = false, redraw = true;
    text[0] = 0;
    zoom = 256; ox = oy = 0;
    bgSetScale(bg, 256, 256); bgSetScroll(bg, 0, 0); bgUpdate();
    while ((keysHeld() & KEY_TOUCH) && pmMainLoop()) { swiWaitForVBlank(); scanKeys(); }
    while (pmMainLoop()) {
        if (redraw) {
            for (int y = 0; y < SH; y++) for (int x = 0; x < SW; x++)
                vram[y * W + x] = RGB15(30,29,26) | BIT(15);
            for (int k = 0; k < 40; k++) {
                char c = KEYS[k];
                if (lower && c >= 'A' && c <= 'Z') c += 32;
                int cx = 3 + (k % 10) * 25, cy = 50 + (k / 10) * 32;
                for (int y = 0; y < 16; y++) for (int x = 0; x < 16; x++)
                    if (glyph(c, x / 2, y / 2)) vram[(cy + y) * W + cx + x] = RGB15(6,6,8) | BIT(15);
            }
            for (int y = 180; y < 188; y++) for (int x = 60; x < 196; x++)   // space bar
                vram[y * W + x] = RGB15(29,13,2) | BIT(15);
            consoleClear();
            iprintf("\n\x1b[33m  TEXT\n\x1b[39m\n  %s_\n\n", text);
            iprintf("  B: erase    R: a/A\n  START: ok   SELECT: cancel\n");
            redraw = false;
        }
        swiWaitForVBlank();
        scanKeys();
        int k = keysDown();
        if (k & KEY_START) break;
        if (k & KEY_SELECT) { text[0] = 0; break; }
        if ((k & KEY_B) && len) { text[--len] = 0; redraw = true; }
        if (k & KEY_R) { lower = !lower; redraw = true; }
        if (k & KEY_TOUCH) {
            touchPosition p;
            touchRead(&p);
            char c = 0;
            if (p.py >= 176) c = ' ';
            else if (p.py >= 42 && p.py < 170 && p.px < 250) {
                c = KEYS[(p.py - 42) / 32 * 10 + p.px / 25];
                if (lower && c >= 'A' && c <= 'Z') c += 32;
            }
            if (c && len < max) { text[len++] = c; text[len] = 0; redraw = true; }
        }
    }
    zoom = z; ox = x0; oy = y0; view();
    refreshAll();
}

static void drawText(const char *text, int x0, int y0) {
    int sc = size > 8 ? 8 : size;   // letters up to 64 pixels
    for (int n = 0; text[n]; n++)
        for (int y = 0; y < 8 * sc; y++) for (int x = 0; x < 8 * sc; x++) {
            int px = x0 + n * 8 * sc + x, py = y0 + y;
            if (px < 0 || px >= cw || py < 0 || py >= ch || !glyph(text[n], x / sc, y / sc)) continue;
            int i = py * W + px;
            keep(cur, i);
            layer[cur][i] = mix(seen(i, cur), ink, opacity) | BIT(15);
            refresh(i);
        }
}

// tap on the icon screen (positions match hud)
static void tapIcons(int x, int y, int slot) {
    if (y >= 24 && y < 48 && x >= 16 && x < 16 + LINE * 24) brush = (x - 16) / 24;
    else if (y >= 48 && y < 72) {
        if (x >= 16 && x < 16 + (NB - LINE) * 24) brush = LINE + (x - 16) / 24;
        else if (x >= 136 && x < 160) stab = !stab;
        else if (x >= 184 && x < 208) sym = (sym + 1) % 4;
    }
    else if (y >= 72 && y < 96) {
        if (x >= 16 && x < 64) wheel();
        else if (x >= 72 && x < 96 && size < 32) size++;            // icon: more
        else if (x >= 96 && x < 128 && size > 1) size--;            // number: less
        else if (x >= 152 && x < 176 && opacity < 16) opacity++;
        else if (x >= 176 && x < 224 && opacity > 1) opacity--;
    } else if (y >= 104 && y < 136 && x >= 16 && x < 16 + NL * 48) {
        int l = (x - 16) / 48;
        if (l == cur) { visible[l] = !visible[l]; refreshAll(); }   // tap again: show/hide
        cur = l;
    } else if (y >= 152) {
        if (x < 80) undo();
        else if (x < 160) redo();
        else message(sdOk && fileIO(slot, true) ? "Saved!" : "Could not save");
    }
}

// calls seg() for each straight piece of the shape
static void shape(int x0, int y0, int x1, int y1, void (*seg)(int, int, int, int)) {
    if (brush == LINE) seg(x0, y0, x1, y1);
    else if (brush == RECT) {
        seg(x0, y0, x1, y0); seg(x1, y0, x1, y1);
        seg(x1, y1, x0, y1); seg(x0, y1, x0, y0);
    } else {
        int cx = (x0 + x1) / 2, cy = (y0 + y1) / 2, rx = abs(x1 - x0) / 2, ry = abs(y1 - y0) / 2;
        int px = cx + rx, py = cy;
        for (int i = 1; i <= 48; i++) {
            int a = i * 32768 / 48;
            int x = cx + rx * cosLerp(a) / 4096, y = cy + ry * sinLerp(a) / 4096;
            seg(px, py, x, y);
            px = x; py = y;
        }
    }
}
static bool erasing;
static void preview(int x0, int y0, int x1, int y1) {   // on screen only
    int dx = x1 - x0, dy = y1 - y0;
    int n = abs(dx) > abs(dy) ? abs(dx) : abs(dy);
    for (int i = 0; i <= n; i++) {
        int x = x0 + (n ? dx * i / n : 0), y = y0 + (n ? dy * i / n : 0);
        if (x < 0 || x >= cw || y < 0 || y >= ch) continue;
        if (erasing) refresh(y * W + x);
        else vram[y * W + x] = ink | BIT(15);
    }
}
static void solid(int x0, int y0, int x1, int y1) {
    int tool = brush;
    brush = PEN;              // outlines are drawn with the pen
    stamp(x0, y0);
    stroke(x0, y0, x1, y1);
    brush = tool;
}

static void barTap(int x, int y) {
    if (!barOn) { barOn = true; return; }
    if (x < 17) {                       // left column
        int b = y / 17;
        if (b >= NLEFT) return;
        if (leftBar[b] >= 0) brush = leftBar[b];
        else if (leftBar[b] == -1) wheel();
        else barOn = false;
        return;
    }
    int b = (x - 18) / 17;              // top row
    if (b == 0) size = size >= 32 ? 1 : size * 2 > 32 ? 32 : size * 2;
    if (b == 1) opacity = opacity >= 16 ? 4 : (opacity / 4 + 1) * 4;
    if (b == 2) undo();
    if (b == 3) redo();
    if (b == 4) cur = (cur + 1) % NL;
}

static void editor(int slot) {
    int ax = 0, ay = 0;
    bool drawing = false;
    int ticks = 0, selTime = 0, tapTime = 0;
    bool barTouch = false;   // toolbar state
    int sx = 0, sy = 0, x0 = 0, y0 = 0, shapeFrames = 0;   // stabilizer and shapes
    bool selUsed = false;
    keysSetRepeat(20, 4);
    int lx = cw / 2, ly = ch / 2;   // last touched point
    cur = ox = oy = 0;
    hBase = hUndo = hTotal = 0;
    zoom = sizeZoom[sizeId];
    refreshAll(); view(); hud();
    while (pmMainLoop()) {
        swiWaitForVBlank();
        scanKeys();
        int k = keysDown(), held = keysHeld();
        int again = keysDownRepeat() & (KEY_A | KEY_B);
        bool sel = held & KEY_SELECT;
        // a quick SELECT on its own swaps the screens
        if (k & KEY_SELECT) { selTime = 0; selUsed = false; }
        if (sel) { selTime++; if (held & ~(KEY_SELECT | KEY_TOUCH)) selUsed = true; }
        if ((keysUp() & KEY_SELECT) && !selUsed && selTime < 20) {
            swapped = !swapped;
            if (swapped) lcdMainOnTop(); else lcdMainOnBottom();
        }
        if ((k & KEY_START) && sel) {
            message(sdOk && exportBMP(slot) ? "Image exported!" : "Export failed");
        } else if (k & KEY_START) {
            if (sdOk && fileIO(slot, true)) return;
            const char *o[] = {"Keep drawing", "Exit without saving"};
            if (menu("Could not save!", o, 2) == 1) return;
            hud();
            continue;
        }
        if (sel) {   // SELECT + button
            if (k & KEY_L) stab = !stab;
            if (k & KEY_R) sym = (sym + 1) % 4;
            if (k & KEY_LEFT) ox -= step;
            if (k & KEY_RIGHT) ox += step;
            if (k & KEY_UP) oy -= step;
            if (k & KEY_DOWN) oy += step;
            if (k & KEY_X) { visible[cur] = !visible[cur]; refreshAll(); }
            if (k & KEY_Y) {
                step_id++;
                for (int i = 0; i < N; i++) if (layer[cur][i]) { keep(cur, i); layer[cur][i] = 0; }
                refreshAll();
            }
            if ((again & KEY_A) && opacity < 16) opacity++;
            if ((again & KEY_B) && opacity > 1) opacity--;
        } else {
            if (k & KEY_LEFT) undo();
            if (k & KEY_RIGHT) redo();
            if (k & KEY_X) cur = (cur + 1) % NL;
            if (k & KEY_Y) wheel();
            if (k & KEY_L) brush = (brush + NB - 1) % NB;
            if (k & KEY_R) brush = (brush + 1) % NB;
            if ((again & KEY_A) && size < 32) size++;
            if ((again & KEY_B) && size > 1) size--;
        }
        // hold Up/Down to zoom
        bool zooming = !(held & KEY_SELECT) && (held & (KEY_UP | KEY_DOWN));
        if (zooming) {
            zoom = (held & KEY_UP) ? zoom * 31 / 32 : zoom * 33 / 32 + 1;
            zoom = zoom < 32 ? 32 : zoom > 640 ? 640 : zoom;
            ox = lx - SW * zoom / 512;
            oy = ly - SH * zoom / 512;
            view();
        }
        if (k || again || (zooming && ++ticks % 8 == 0) || (keysUp() & (KEY_UP | KEY_DOWN | KEY_SELECT))) { view(); hud(); }

        // lifting the stylus turns the preview into a real shape
        if (!(keysHeld() & KEY_TOUCH) || swapped || !ISSHAPE(brush)) {
            if (shapeFrames > 1 && !ISSHAPE(brush)) refreshAll();   // tool changed: cancel
            else if (shapeFrames > 1) {
                erasing = true; shape(x0, y0, ax, ay, preview);
                step_id++;
                memset(mask, 0, sizeof(mask));
                shape(x0, y0, ax, ay, solid);
            }
            shapeFrames = 0;
        }
        barShow(!swapped);
        if (swapped) {
            drawing = false;
            if (keysHeld() & KEY_TOUCH) {
                if (++tapTime == 2) {   // second frame: reliable position
                    touchPosition p;
                    touchRead(&p);
                    tapIcons(p.px, p.py, slot);
                    view(); hud();
                }
            } else tapTime = 0;
        } else if ((keysHeld() & KEY_TOUCH) && !drawing && !barTouch && ({
                       touchPosition q; touchRead(&q); onBar(q.px, q.py); })) {
            touchPosition q;
            touchRead(&q);
            barTap(q.px, q.py);
            barTouch = true;
            view(); hud();
        } else if (barTouch) {
            if (!(keysHeld() & KEY_TOUCH)) barTouch = false;
        } else if ((held & KEY_TOUCH) && visible[cur]) {
            touchPosition p;
            touchRead(&p);
            int x = ox + p.px * zoom / 256, y = oy + p.py * zoom / 256;
            lx = x; ly = y;
            bool inside = x >= 0 && x < cw && y >= 0 && y < ch;
            if (brush == PICKER) {
                if (inside) { ink = seen(y * W + x, NL - 1) & 0x7FFF; picked = true; }
                if (!drawing) hud();
                drawing = true;
            } else if (ISSHAPE(brush)) {
                if (++shapeFrames == 2) {          // start point
                    x0 = ax = x; y0 = ay = y;
                } else if (shapeFrames > 2 && (x != ax || y != ay)) {
                    erasing = true; shape(x0, y0, ax, ay, preview);
                    ax = x; ay = y;
                    erasing = false; shape(x0, y0, ax, ay, preview);
                }
                drawing = true;
            } else if (brush == TEXT) {
                if (!drawing && inside) {
                    char text[25];
                    typeText(text, 24);
                    if (text[0]) { step_id++; drawText(text, x, y); }
                    hud();
                }
                drawing = true;
            } else {
                if (stab && brush != BUCKET) {     // follow the stylus smoothly
                    if (!drawing) { sx = x * 16; sy = y * 16; }
                    else { sx += (x * 16 - sx) / 4; sy += (y * 16 - sy) / 4; }
                    x = sx / 16; y = sy / 16;
                }
                if (!drawing) {
                    step_id++;
                    memset(mask, 0, sizeof(mask));
                    if (brush == BUCKET) { if (inside) bucket(x, y); }
                    else if (brush == SPRAY) spray(x, y);
                    else stamp(x, y);
                    drawing = true;
                } else if (brush == SPRAY) spray(x, y);
                else if (brush != BUCKET) stroke(ax, ay, x, y);
                ax = x; ay = y;
            }
        } else drawing = false;
    }
}

// start menu, top screen: tiles made from the user's drawing
#define TITLE_TILE 736
static const u16 titleGfx[] = {
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0xEEE1,0x1111,0xE731,0x1111,0x7111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0xEEEE,0x19EE,0xDFFF,0x1137,0x4FFF,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0xE411,0xEEEE,0x2111,0xFFE5,0x1111,0xFFC1,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0xEEEE,0x1116,0x238F,0x1111,0x1116,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x8C81,0x1111,0xFFF4,0x1116,0xFFF6,0x1118,0xFFF3,0x1116,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0xE811,0xEEEE,0x4111,0xFFE7,0x1111,0xFF31,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0xEEEE,0xCDEE,0xBCFF,0xFFDC,0x115F,0x5111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1269,0x1111,0x9FFF,0x1113,0xFFE9,0x117E,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0xCC96,0xD511,0xABFF,0xFF71,0x1129,0x6FF5,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x148B,0x8111,0xDFDB,0xD227,0xB411,0xFFFF,0x1111,0xFFF8,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1118,0x1111,0x111A,0x1111,0x111C,0x1111,0x111D,0x1111,
    0x1111,0x4111,0x1111,0x2111,0x1111,0x2111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1EFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,
    0x1111,0x7FE1,0x1111,0x19F6,0x1111,0x11CD,0x8111,0x113E,0xF511,0x1116,0x9E21,0x1111,0x2CC1,0x1111,0x13E8,0x1111,
    0x7A51,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x3111,
    0x1111,0x1111,0x5111,0x1111,0xE211,0x1111,0xE811,0x1111,0xED11,0x1111,0xEF71,0x1111,0xEFE3,0x1111,0xEFFD,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1122,
    0x1111,0xFC11,0x1111,0xF911,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,
    0x111F,0x1111,0x111F,0x1111,0x111F,0x1111,0x111F,0x1111,0x111F,0x1111,0x111F,0x1111,0x111F,0x1111,0x111F,0x1111,
    0xF921,0x19FF,0x6111,0x8FFF,0x1111,0xFFF7,0x1111,0xFFB1,0x1111,0xFF41,0x1111,0xFB11,0x1111,0xF511,0x1111,0xE111,
    0x1111,0x1111,0x1111,0x6111,0x1114,0xA111,0x111D,0xD111,0x117F,0xE111,0x11CF,0xF111,0x14FF,0xE111,0x18FF,0xB111,
    0x19FD,0x1111,0x13FF,0x1111,0x11EF,0x1111,0x11DF,0x1111,0x11EF,0x1111,0x15FF,0x1111,0x1BFF,0x1111,0x7FFF,0x1111,
    0x1111,0xFF91,0x1111,0xFD11,0x1111,0xF611,0x1111,0xC111,0x1111,0x7111,0x1111,0x2111,0x1111,0x1111,0x1111,0x1111,
    0x111E,0x1111,0x112F,0x1111,0x113F,0x1111,0x115F,0x1111,0x116F,0x1111,0x117F,0x1111,0x119C,0x1111,0x1144,0x1111,
    0x1CFF,0x5111,0x1CFF,0xE211,0x1CFF,0xDC11,0x1CFF,0x4F81,0x1CFF,0x1AF5,0x2CFF,0x4FFE,0xCCFF,0xCFFF,0xFFFF,0xFFD5,
    0x116F,0x1111,0x111A,0x1111,0x1112,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1118,0x1111,
    0x1111,0x1111,0x1111,0xC611,0x2111,0xFFD7,0x6111,0xFFBA,0x1111,0xF611,0x1111,0xD111,0x1111,0xB111,0x1111,0xA111,
    0x11A4,0xC411,0x11FF,0xFF51,0x11FF,0xFFE3,0x21FF,0xC68C,0xA1FF,0x1116,0x97FF,0x1111,0x2DFF,0x1111,0x17FF,0x1111,
    0x13CE,0x1111,0x1BFF,0x1111,0x1EFF,0x1111,0x1DFF,0x1111,0x1375,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0xB511,0x1111,0xCC71,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x5111,0x1114,0xFD83,0x1115,0xFFFF,0x1115,0xFFFF,0x1115,0xFFE4,0x1115,0xFFA1,0x1115,0xFF71,0x1115,0xFF61,0x1115,
    0x1111,0xE711,0x1111,0xDD21,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xFFFF,0x9999,0xFFFD,0xDDDD,0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,
    0x1149,0x1111,0x116D,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1111,0x1111,0x1111,0x7111,0x1111,0xF711,0x1111,0xFF41,0x1111,0xFFA1,0x1111,0xFFC1,0x1111,0xFFB1,0x1111,0xBD51,
    0xFD93,0xBEFF,0x37DE,0xE732,0x112B,0x3111,0x1115,0x1111,0x1115,0x1111,0x1117,0x1111,0x1116,0x1111,0x1112,0x1111,
    0x1115,0x1111,0x119F,0x1111,0x16FE,0x1111,0x1CF8,0x1111,0x1FF4,0x1111,0x3FF3,0x1111,0x4FF3,0x1111,0x4FF3,0x1111,
    0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,
    0x1111,0xB111,0x1111,0x8111,0x1111,0x5111,0x1111,0x3111,0x1111,0x2111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1BFF,0x7111,0x1EFF,0x1111,0x2FFF,0x1111,0x4FFF,0x1111,0x5FFF,0x1111,0x5FFF,0x1111,0x6FFF,0x1111,0x7FFF,0x1111,
    0xFFFF,0x1115,0xFFFD,0x116F,0xFFF4,0x29FF,0xFE51,0xDFFF,0xB211,0xFFFF,0x1111,0xFFF8,0x1111,0xFD41,0x1111,0xB211,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1114,0x1111,0x117F,0x1111,0x2BFF,0x1111,0xEFFF,0x1115,0xFFFF,0x119F,
    0x8FFF,0xFF51,0x1DFF,0xF911,0x1CFF,0xD211,0x1CFF,0x4111,0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,
    0x113F,0x1111,0x11CF,0x1111,0x17FF,0x1111,0x3FFF,0x1111,0xCFF9,0x1111,0xFFD2,0x1117,0xFF51,0x113E,0xFA11,0x11BF,
    0x1111,0xA111,0x1111,0xA111,0x1111,0xA111,0x1111,0xA111,0x1111,0xA111,0x1111,0xA111,0x1111,0xA111,0x1111,0xA111,
    0x12FF,0x1111,0x11FF,0x1111,0x11FF,0x1111,0x11FF,0x1111,0x11FF,0x1111,0x11FF,0x1111,0x11FF,0x1111,0x11FF,0x1111,
    0xFF61,0x1115,0xFF61,0x1115,0xFF61,0x1115,0xFF61,0x1115,0xFF61,0x1115,0xFF61,0x1115,0xFF61,0x1115,0xFF61,0x1115,
    0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,0xEFB1,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x6111,0x1111,0xF711,0x1111,0xFF51,
    0x1111,0x1111,0x1111,0xA311,0x1111,0xDFB4,0xC411,0x15CF,0xDF92,0x1115,0x29FE,0x1111,0x115F,0x1111,0x1117,0x1111,
    0x5FF4,0x1111,0x5FFF,0x1111,0x5FF8,0x1111,0x5FF3,0x1111,0x5FF3,0x1111,0x5FF3,0x1111,0x5FF3,0x1111,0x5FF3,0x1111,
    0x1111,0x1111,0x1111,0x2111,0x1111,0x3111,0x1111,0x4111,0x1111,0x7111,0x1111,0x9111,0x1111,0xD111,0x1111,0xF311,
    0x6FFF,0x1111,0x6FFF,0x1111,0x4FFF,0x1111,0x3FFF,0x1111,0x1EFF,0x1111,0x1CFF,0x1111,0x18FF,0x1741,0x14FF,0x3F51,
    0xFFF7,0x2BFF,0xFD41,0xCFFF,0xB211,0xFFFF,0x1111,0xFFFA,0x1111,0xFFA1,0x1111,0xFC11,0x1111,0xF411,0x1111,0xC111,
    0x1111,0x1111,0x1111,0x1111,0x1119,0x1111,0x115F,0x1111,0x11CF,0x1111,0x14FF,0x1111,0x18FF,0x1111,0x1AFF,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x2111,0x1111,0x2111,0x1111,0x4111,0x1111,0x9111,0x1111,0xF941,
    0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,0x1CFF,0x1111,0x1EFF,0x1111,0x5FFF,0x1111,0xEFFF,0x1137,
    0xE211,0x17FF,0x7111,0x3EFF,0x1111,0xBFFC,0x1111,0xFFF4,0x1111,0xFFB1,0x1111,0xFF51,0x1111,0xFF31,0x2111,0xFFB5,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1117,0x1111,0x114F,0x1111,0x12DF,0x1111,0x1BFF,0x1111,0xBFFF,0x1114,
    0x1111,0xA111,0x1111,0xA111,0x1111,0xA111,0x1111,0xA111,0x1111,0xA111,0x1111,0xC111,0x1111,0xF411,0x1111,0xFE72,
    0x11FF,0x1111,0x11FF,0x1111,0x11FF,0x1111,0x11FF,0x1111,0x12FF,0x1111,0x14FF,0x1111,0x1AFF,0x1111,0x9FFF,0x1113,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x4111,
    0xFF61,0x1115,0xFF61,0x1115,0xFF61,0x1115,0xFF61,0x1116,0xFF71,0x1117,0xFFA1,0x1119,0xFFE2,0x112E,0xFFFB,0x14CF,
    0xEFB1,0x1111,0xEFB1,0x1111,0xFFB1,0x1111,0xFFB1,0x1111,0xFFA1,0x1113,0xFF91,0x1116,0xFF61,0x436E,0xFE21,0xFFFF,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1461,0x1111,0x11D9,0x1111,0x114E,0x1111,
    0x1111,0xCFD1,0x1111,0x8FF5,0x1111,0x8FF9,0x1111,0xAFFA,0x1111,0xEFFA,0x1111,0xFFF8,0x1111,0xFFF4,0x1111,0xFFA1,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x5111,0x1119,0xE811,0x68CF,0x4ED8,0xFFFF,0x13CF,
    0x5FF3,0x1111,0x5FF3,0x1111,0x5FF4,0x1111,0x5FF9,0x1111,0x7FFE,0x1111,0xCFF4,0x2111,0xFFE1,0x5D8B,0xFFA1,0x1BFF,
    0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF811,0x1111,0xF911,0x1111,0xFC11,0x1111,0xFF41,0x4111,0xFFE8,
    0x111F,0x1111,0x111F,0x1111,0x111F,0x1111,0x111F,0x1111,0x111F,0x1111,0x112F,0x1111,0x116F,0x4111,0xBCFF,0xFECB,
    0x1111,0xF811,0x1111,0xFE21,0x1111,0xFF91,0x1111,0xFFF5,0x5111,0x7FFE,0xF821,0x1AFF,0xFFE8,0x117F,0xAFFF,0x1114,
    0x11DF,0x9F31,0x117F,0xEF11,0x111D,0xFD11,0x1114,0xFB11,0x1111,0xFA11,0x1111,0xF811,0x1111,0xF611,0x1111,0xF411,
    0x1111,0x1111,0x1111,0x1111,0x1116,0x1111,0x111D,0x1111,0x119F,0x1111,0x17FF,0x1111,0x8FFF,0x1111,0xFDDF,0x137D,
    0x1111,0x9111,0x1111,0x8111,0x1111,0x9111,0x1111,0xD111,0x1111,0xF511,0x1111,0xFE31,0x1111,0xFFE4,0x9411,0x6EFF,
    0x1AFF,0x1111,0x19FF,0x1111,0x17FF,0x1111,0x12FF,0x1111,0x11AF,0x1111,0x113E,0x1111,0x1116,0x1111,0x1111,0x1111,
    0x1111,0xFFF1,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xFFFF,0x13FF,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xF211,0xFFFF,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xFFFF,0x118F,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x8111,0xFFFF,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xFFFF,0x17EF,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1111,0xFEA1,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xFFFF,0xEFFF,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1116,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xF611,0xBFFF,0x2111,0x1366,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1113,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1111,0xFA11,0x1111,0x3111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xDFFF,0x1117,0x1466,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xFF41,0x11AF,0x6411,0x1113,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xF811,0xFFFF,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xFFFF,0xDEFF,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x127B,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1111,0xF211,0x1111,0x9111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x4118,0xEFFA,0x1113,0x8621,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0xFFFE,0x13AF,0x5899,0x1112,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x14CC,0x19C5,0x117B,0x12C1,0x116A,0x1181,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x3111,0x1111,0x6111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x3E78,0xE211,0x5819,0xD211,0x1117,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1881,0x1111,0x1871,0x1111,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x7111,0x112E,0x5111,0x112E,0x1111,0x112B,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x8111,0x13E7,0x9311,0x1481,0x7611,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1A61,0x1111,0x1951,0x1111,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x1111,0x2111,0x1112,
    0x116A,0x1181,0x116A,0x1171,0x116A,0x1171,0x116A,0x6171,0x116A,0x4171,0x116A,0x1171,0x116A,0x1171,0x116A,0x1171,
    0x1111,0x1111,0x1111,0x1111,0x5312,0x1111,0xFE2D,0xC414,0xB48E,0xC218,0x515D,0x9119,0x311C,0x811A,0x311C,0x811A,
    0x1111,0x1111,0x1111,0x1111,0x1622,0x1111,0x8FB4,0x8111,0xC869,0x8411,0xD118,0x3911,0xC115,0x1C11,0xC115,0x1D11,
    0x1111,0x6111,0x1111,0x7111,0x1166,0x8311,0x1997,0xC711,0x5C11,0x7111,0x9711,0x7111,0xD311,0x7111,0xE111,0x7111,
    0x1117,0x1111,0x1117,0x1111,0x1238,0x1111,0x13AC,0xC411,0x1117,0xE811,0x1117,0xD111,0x1117,0xC111,0x1117,0xC111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x6311,0x1111,0x7941,0x1111,0x1191,0x1111,0x1164,0x1111,0x1138,0x1111,0x112A,
    0x1111,0x1111,0x1111,0x1111,0x1112,0x1111,0x111C,0x1881,0x115B,0x18C4,0x1169,0x1861,0x1112,0x1851,0x1111,0x1851,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1264,0x5111,0x1B48,0xB111,0x3912,0xD111,0x4812,0x5111,0x4811,0x1111,0x4D51,
    0x1111,0x112B,0x1111,0x112B,0x1111,0x112B,0x1111,0x112B,0x1111,0x112B,0x1111,0x112B,0x1111,0x112B,0x1111,0x112B,
    0x7711,0x1111,0x7711,0x1111,0x8831,0x1123,0xCC71,0x113A,0x7711,0x1111,0x7711,0x1111,0x7711,0x1111,0x7711,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x2631,0x1111,0xB393,0xC312,0x7149,0xB215,0x614B,0x7116,0x6125,0x7116,0xC411,0x7116,
    0x1111,0x1111,0x1111,0x1111,0x2612,0x1111,0x9FA6,0x1111,0xD779,0x1111,0xD11A,0x1111,0xB116,0x1111,0xB116,0x1111,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x2211,0x1111,0x4D41,0x1111,0xAE51,0x1111,0x5B11,0x1111,0x3A11,0x1111,0x3A11,
    0x1111,0x1111,0x1111,0x1111,0x1153,0x2111,0x18FE,0xA711,0x2F64,0xBA21,0x5B11,0xD311,0x7811,0xC211,0x9611,0xB211,
    0x1111,0x1111,0x1111,0x1111,0x1151,0x6611,0x14F5,0xA791,0x1396,0x1174,0x1112,0x1139,0x1111,0x111C,0x1111,0x111D,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1411,0x1119,0x1AC3,0x114D,0x1A82,0x1197,0x1A31,0x11C4,0x1A31,0x11E1,0x1A31,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1461,0x1111,0x4D78,0x5111,0xA414,0x9111,0xE111,0xC111,0xE999,0xB111,0x3333,
    0x1111,0x1111,0x1111,0x1111,0x1111,0x1263,0x4111,0x1C79,0x9111,0x5C11,0x6411,0x5911,0x3812,0x1211,0x1A11,0x1111,
    0x6111,0x1112,0xA111,0x1112,0xF411,0x1135,0xD611,0x1169,0xB111,0x1112,0xB111,0x1112,0xB111,0x1112,0xB111,0x1112,
    0x116A,0x1171,0x1169,0x1171,0x1178,0x1171,0x1187,0x1161,0x11B4,0x1172,0x14D1,0x1137,0xAD51,0x8117,0x2211,0x1111,
    0x311C,0x811A,0x311C,0x811A,0x311C,0x811A,0x311C,0x811A,0x311C,0x911A,0x512E,0xA11C,0xB2AC,0xC56C,0x1111,0x1111,
    0xC115,0x1E11,0xC115,0x1E11,0xC115,0x3D11,0xC115,0x6B11,0xC115,0x9711,0xE216,0xD212,0xC83B,0x4119,0x1111,0x1111,
    0xE111,0x7111,0xD111,0x7111,0xD111,0x7111,0xB211,0x7111,0x7511,0x7111,0x3A13,0x9111,0x16CD,0xC511,0x1111,0x1111,
    0x1117,0xC111,0x1117,0xC111,0x1117,0xC111,0x1117,0xC111,0x1117,0xC111,0x1119,0xE111,0x117C,0xC921,0x1111,0x1111,
    0x1111,0x111B,0x1111,0x112B,0x1111,0x114A,0x1111,0x1188,0x1111,0x12E5,0x1113,0xADD1,0x112A,0xCE41,0x1111,0x1111,
    0x1111,0x1851,0x1111,0x1851,0x1111,0x1851,0x1152,0x1851,0x1127,0x1951,0x1119,0x1B71,0x1112,0x6CB4,0x1111,0x1111,
    0x1111,0x4877,0x5111,0x4818,0xB111,0x4811,0xC111,0x4811,0xE211,0x5B11,0xF111,0xB789,0x9111,0xD45E,0x1111,0x1111,
    0x1111,0x112B,0x1111,0x112B,0x1111,0x112B,0x1111,0x112B,0x1111,0x113B,0x1114,0x114D,0x9112,0x13BC,0x1111,0x1111,
    0x7711,0x1111,0x7711,0x1111,0x7711,0x1111,0x7711,0x1111,0x7711,0x1111,0x9911,0x1111,0xCC61,0x1117,0x1111,0x1111,
    0x6851,0x7116,0x6193,0x7116,0x613A,0x7116,0x611C,0x7116,0x912F,0x7117,0x78AD,0x815C,0x27E7,0xC43E,0x1111,0x1111,
    0xB116,0x1111,0xB116,0x1111,0xB116,0x1111,0xB116,0x1111,0xB116,0x1112,0xD118,0x1114,0xC74C,0x111A,0x1111,0x1111,
    0x1111,0x3A11,0x1111,0x3A11,0x1111,0x3A11,0x1111,0x3A11,0x1111,0x3A11,0x1111,0xAA11,0x1111,0x6A11,0x1111,0x3A11,
    0x9511,0xB211,0x8511,0xB211,0x7611,0xB211,0x4711,0xB211,0x1A11,0xB211,0x1842,0xD411,0x12BD,0xCB21,0x1111,0x1111,
    0x1111,0x111E,0x1111,0x111E,0x1111,0x113D,0x1111,0x115B,0x1111,0x1197,0x1111,0x13D2,0x1119,0xCD51,0x1111,0x1111,
    0x11E1,0x1A31,0x11D1,0x1A31,0x11D1,0x1A31,0x11B2,0x1A31,0x1176,0x1A31,0x112B,0x1A31,0x1115,0x1941,0x1111,0x1851,
    0xB211,0x1111,0xC211,0x1111,0xD111,0x1111,0xD111,0x3113,0xA111,0x8118,0x5111,0x7B9F,0x1111,0x19E8,0x1111,0x1111,
    0x1B11,0x1111,0x2B11,0x1111,0x4A12,0x1111,0x8914,0x5211,0xE511,0x2712,0xE111,0x19AD,0x4111,0x12CE,0x1111,0x1111,
    0xB111,0x1112,0xB111,0x1112,0xB111,0x1112,0xB111,0x1113,0xA111,0x1113,0x9111,0x1168,0x5111,0x115E,0x1111,0x1111
};
static const u16 titleMap[32 * 24] = {
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,1,2,3,4,0,0,0,0,5,0,0,0,0,
    0,0,0,0,0,0,6,7,8,0,9,10,11,0,0,0,
    0,0,0,12,13,14,0,0,0,0,0,15,0,16,17,0,
    0,18,0,0,0,0,19,20,21,22,23,24,25,0,0,0,
    0,0,0,0,26,27,0,28,29,30,31,32,0,33,34,35,
    36,37,38,0,0,0,39,20,40,41,42,43,0,0,0,0,
    0,0,0,0,44,45,0,46,47,0,0,48,0,0,49,0,
    50,51,52,0,0,0,39,20,53,54,0,55,56,0,0,0,
    0,0,0,57,58,59,60,61,62,0,63,64,0,0,65,66,
    67,68,69,0,0,0,70,71,72,73,74,75,76,0,0,0,
    0,0,0,77,78,79,80,81,82,0,83,84,85,0,86,87,
    88,89,90,0,0,0,91,92,93,94,95,96,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,97,0,0,98,99,0,100,0,101,0,102,0,0,0,0,
    0,103,0,0,104,0,0,0,0,0,0,0,0,0,0,0,
    0,105,106,107,108,109,110,111,112,113,0,114,115,116,117,118,
    119,120,121,122,123,0,0,0,0,0,0,0,0,0,0,0,
    0,124,125,126,127,128,129,130,131,132,0,133,134,135,136,137,
    138,139,140,141,142,0,0,0,0,0,0,0,0,0,0,0
};
static const u8 titleGray[15] = {9,10,11,12,13,15,16,17,18,19,21,22,23,24,26};
static void drawTitle(void) {
    consoleClear();
    for (int i = 0; i < 15; i++)
        BG_PALETTE_SUB[13 * 16 + 1 + i] = RGB15(titleGray[i], titleGray[i], titleGray[i]);
    for (u32 i = 0; i < sizeof(titleGfx) / 2; i++) con->fontBgGfx[TITLE_TILE * 16 + i] = titleGfx[i];
    for (int i = 0; i < 32 * 24; i++) con->fontBgMap[i] = (TITLE_TILE + titleMap[i]) | (13 << 12);
}

int main(void) {
    videoSetMode(MODE_5_2D);
    vramSetBankA(VRAM_A_MAIN_BG_0x06000000);
    vramSetBankB(VRAM_B_MAIN_BG_0x06020000);
    vramSetBankD(VRAM_D_MAIN_BG_0x06040000);
    lcdMainOnBottom();
    con = consoleDemoInit();
    loadIcons();
    barInit();
    // theme: cream paper, graphite text, chalk orange titles
    BG_PALETTE_SUB[0] = RGB15(9,9,9);
    BG_PALETTE_SUB[255] = RGB15(25,25,25);
    BG_PALETTE_SUB[63] = RGB15(29,13,2);
    bg = bgInit(3, BgType_Bmp16, BgSize_B16_512x512, 0, 0);
    vram = bgGetGfxPtr(bg);
    BG_PALETTE[0] = RGB15(22,20,17);   // border color
    sdOk = fatInitDefault();
    soundEnable();

    const u16 *image = (const u16 *)kritadsBitmap;
    while (pmMainLoop()) {
        barShow(false);
        swapped = false; lcdMainOnBottom();
        blank();
        zoom = 256; ox = oy = 0; bgSetScale(bg, 256, 256); bgSetScroll(bg, 0, 0); bgUpdate();
        for (int y = 0; y < SH; y++) for (int x = 0; x < SW; x++)
            vram[y * W + x] = image[y * SW + x] | BIT(15);
        drawTitle();
        int m = -1;
        while (m < 0 && pmMainLoop()) {
            swiWaitForVBlank();
            scanKeys();
            int k = keysDown();
            if (k & KEY_A) m = 0;
            if (k & KEY_X) m = 1;
            if (k & KEY_SELECT) m = 3;
            if (k & KEY_TOUCH) {
                touchPosition p;
                touchRead(&p);
                if (p.py < 36 && p.px >= 176) m = 3;                    // Settings
                else if (p.px < 130 && p.py >= 100 && p.py < 140) m = 0;  // New File
                else if (p.px < 130 && p.py >= 148 && p.py < 188) m = 1;  // Open File
            }
        }
        if (m == 3) {
            const char *o[] = {"Move step: 8", "Move step: 16", "Move step: 32",
                               songId < 0 ? "Song: off" : "Song: on"};
            int c = menu("OPTIONS", o, 4);
            if (c == 3) toggleSong();
            else if (c >= 0) step = 8 << c;
            continue;
        }
        if (!sdOk) {
            message("No SD card: cannot save");
            if (m == 0) {
                int z = menu("BOARD SIZE", sizeName, NSIZES);
                if (z < 0) continue;
                setSize(z);
                editor(0);
            }
            continue;
        }
        int slot = pickSlot(m == 0 ? "NEW FILE" : "VIEW FILES");
        if (slot < 0) continue;
        char path[32];
        bool used = exists(slot, path);
        const char *yn[] = {"No", "Yes"};
        if (m == 0) {
            if (used && menu("Overwrite this file?", yn, 2) != 1) continue;
            int z = menu("BOARD SIZE", sizeName, NSIZES);
            if (z < 0) continue;
            setSize(z);
            refreshAll();
            editor(slot);
            continue;
        }
        if (!used) { message("This file is empty"); continue; }
        const char *act[] = {"Open", "Delete"};
        int op = menu("FILE", act, 2);
        if (op == 0) {
            if (fileIO(slot, false)) editor(slot);
            else message("Could not open");
        } else if (op == 1 && menu("Delete this file?", yn, 2) == 1) {
            message(remove(path) == 0 ? "File deleted" : "Could not delete");
        }
    }
    return 0;
}
