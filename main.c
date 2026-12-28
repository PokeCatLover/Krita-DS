// Krita DS - unofficial, not based on Krita's source code
// Modified with Krita-like Layer Blend Modes, Alpha Lock, Smudge Brush, and Layer Flip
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

enum { PEN, PENCIL, CRAYON, MARKER, SMUDGE, ERASER, SPRAY, BUCKET, PICKER, TEXT, LINE, RECT, ELLIPSE, PIXEL, NB };
#define ISSHAPE(b) ((b) >= LINE && (b) <= ELLIPSE)
static const char *brushes[] = {"Pen", "Pencil", "Crayon", "Highlighter", "Smudge", "Eraser", "Airbrush", "Bucket", "Eyedropper", "Text", "Line", "Rectangle", "Ellipse", "Pixel"};
static const char *colorNames[] = {"Black", "Red", "Blue", "Green", "Yellow", "Pink", "Orange", "Purple"};
static const u16 colors[] = {
    RGB15(0,0,0), RGB15(28,3,3), RGB15(3,8,28), RGB15(3,22,6),
    RGB15(31,29,0), RGB15(31,10,22), RGB15(31,17,0), RGB15(18,4,26)
};

static u16 layer[NL][N];     // 0 = transparent
static u8 mask[N], visible[NL];
static u8 blendMode[NL];     // 0 = Normal, 1 = Multiply, 2 = Screen
static bool alphaLock[NL];   // true = paint only over existing pixels
static u16 smudgeColor = 0;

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
    songId = soundPlaySample(song_bin, SoundFormat_8Bit, len, 11025, 127, 64, true, 0);
}
static bool stab;
static int sym;   // 0 off, 1 vertical axis, 2 horizontal, 3 both
static const bool swapped = false;
static int curSlot;
static int nl = 1;   // layers in use
static PrintConsole *con;   // its font is used by the text tool
static u16 ink = 0;           // current color
static bool picked;
static int bg, brush, color, size = 5, cur, opacity = 16, zoom = 256, ox, oy, step = 16;
static bool sdOk;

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
static u16 screenBlend(u16 d, u16 s) {
    int r = 31 - ((31 - (d & 31)) * (31 - (s & 31)) / 31);
    int g = 31 - ((31 - ((d >> 5) & 31)) * (31 - ((s >> 5) & 31)) / 31);
    int b = 31 - ((31 - ((d >> 10) & 31)) * (31 - ((s >> 10) & 31)) / 31);
    return RGB15(r, g, b);
}

// color seen at pixel i, compositing bottom-to-top with blend modes
static u16 seen(int i, int top) {
    u16 res = WHITE;
    for (int l = 0; l <= top; l++) {
        if (!visible[l] || !layer[l][i]) continue;
        u16 c = layer[l][i];
        if (blendMode[l] == 1) res = multiply(res, c);
        else if (blendMode[l] == 2) res = screenBlend(res, c);
        else res = c;
    }
    return res | BIT(15);
}
static void refresh(int i) {   // outside the board shows the border
    vram[i] = (i % W < cw && i / W < ch) ? seen(i, NL - 1) : 0;
}
static void refreshAll(void) { for (int i = 0; i < N; i++) refresh(i); }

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
    int r = size / 2 + 1;
    for (int n = 0; n < size; n++) {
        int x = rand() % (2 * r + 1) - r, y = rand() % (2 * r + 1) - r;
        int px = cx + x, py = cy + y;
        if (x * x + y * y > r * r || px < 0 || px >= cw || py < 0 || py >= ch) continue;
        int i = py * W + px;
        if (alphaLock[cur] && !layer[cur][i]) continue;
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
static bool match(int i, u16 target) {
    if (alphaLock[cur] && !layer[cur][i]) return false;
    return !mask[i] && seen(i, cur) == target;
}
static void bucket(int x, int y) {
    int i0 = y * W + x;
    if (alphaLock[cur] && !layer[cur][i0]) return;
    int top = 0;
    u16 target = seen(i0, cur);
    memset(mask, 0, sizeof(mask));
    stack[top++] = i0;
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

static void stamp1(int cx, int cy) {   // "size" is the width in pixels
    int w = brush == MARKER ? size / 2 + 1 : size, h = size;
    for (int y = -(h / 2); y < h - h / 2; y++) for (int x = -(w / 2); x < w - w / 2; x++) {
        int px = cx + x, py = cy + y;
        if (px < 0 || px >= cw || py < 0 || py >= ch) continue;
        int u = 2 * x + !(w & 1), v = 2 * y + !(h & 1);
        if (brush != MARKER && brush != PIXEL && u * u + v * v > size * size) continue;
        int i = py * W + px;
        u16 *p = &layer[cur][i];
        if (brush == ERASER) { if (*p) { keep(cur, i); *p = 0; refresh(i); } continue; }
        if (alphaLock[cur] && !(*p)) continue;   // Alpha Lock protection
        u16 old = seen(i, cur);
        if (brush == SMUDGE) {
            if (!smudgeColor) smudgeColor = old;
            smudgeColor = mix(smudgeColor, old, 8);
            mask[i] = 1;
            keep(cur, i);
            *p = mix(old, smudgeColor, opacity) | BIT(15);
            refresh(i);
            continue;
        }
        if ((opacity < 16 || brush == MARKER) && mask[i]) continue;
        u16 c;
        if (brush == PENCIL) { if (rand() % 3) continue; c = mix(old, ink, 9); }
        else if (brush == CRAYON) { if (paper(px, py) <= 5) continue; c = mix(old, ink, 13); }
        else if (brush == MARKER) c = multiply(old, ink);
Use o código com cuidado.
else c = ink;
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
int gap = 1 + size / 10;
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
fwrite(blendMode, 1, NL, f);
fwrite(alphaLock, 1, NL, f);
} else {
fseek(f, 0, SEEK_END);
long fsize = ftell(f);
if (fsize == (long)(3 + 3 * sizeof(layer[0]))) n = 3;   // old 3-layer file
rewind(f);
memset(layer, 0, sizeof(layer));
memset(visible, 1, NL);
memset(blendMode, 0, NL);
memset(alphaLock, 0, NL);
a = fread(visible, 1, n, f);
b = fread(layer, 1, n * sizeof(layer[0]), f);
u8 id = 2;
if (fread(&id, 1, 1, f) != 1 || id >= NSIZES) id = 2;   // older files
setSize(id);
// Read extended Krita DS metadata if present
if (fread(blendMode, 1, NL, f) != NL) memset(blendMode, 0, NL);
if (fread(alphaLock, 1, NL, f) != NL) memset(alphaLock, 0, NL);
}
bool ok = a == n && b == n * sizeof(layer[0]);
return fclose(f) == 0 && ok;
}
static void blank(void) {
memset(layer, 0, sizeof(layer));
memset(visible, 1, NL);
memset(blendMode, 0, NL);
memset(alphaLock, 0, NL);
}
// 24x24 icons, one bit per pixel. Tools first, then the screen icons.
// Added Smudge droplet icon at index 4.
enum { I_LAYER = NB, I_HIDDEN, I_UNDO, I_REDO, I_SAVE, I_SIZE, I_OPACITY, I_WHEEL, I_STAB, I_SYMV, I_SYMH, NICONS };
static const u32 icons[NICONS][24] = {
{0x000000,0x000000,0x000000,0x000000,0x000000,0x007E00,0x00FF00,0x01FF80,0x03FFC0,0x07FFE0,0x07FFE0,0x07FFE0,0x07FFE0,0x07FFE0,0x07FFE0,0x03FFC0,0x01FF80,0x00FF00,0x007E00,0x000000,0x000000,0x000000,0x000000,0x000000}, // PEN
{0x000000,0x000000,0x000000,0x000000,0x000000,0x3030F8,0x3871F8,0x1871F8,0x1879F8,0x1879F8,0x1CFBF8,0x0CDBF8,0x0CDBF8,0x0FDFF8,0x079EF8,0x079EF8,0x078EF8,0x078EF8,0x030CF8,0x000000,0x000000,0x000000,0x000000,0x000000}, // PENCIL
{0x000000,0x7E0000,0x7F0000,0x7F8000,0x7F8000,0x7FC000,0x3FC000,0x3FC000,0x1F0000,0x0E7000,0x06F000,0x01E000,0x018F80,0x00BFC0,0x003FE0,0x003FE0,0x003FE0,0x003FE0,0x003FF0,0x003FF0,0x001FF8,0x000FFC,0x0001F8,0x000000}, // CRAYON
{0x000000,0x000000,0x000000,0x002000,0x007000,0x00F800,0x01F800,0x03FC00,0x07FE00,0x0FFF00,0x1FFF00,0x3FFF80,0x1FFFC0,0x07FFA0,0x03FF60,0x01FEF0,0x00FDF0,0x003BF0,0x0017F8,0x000FF8,0x000000,0x1FFFF8,0x1FFFF8,0x000000}, // MARKER
{0x000000,0x000000,0x001800,0x003C00,0x007E00,0x00FF00,0x01FF80,0x03FFC0,0x07FFE0,0x0FFFF0,0x0FFFF0,0x1FFFF8,0x1FFFF8,0x1FFFF8,0x1F7FF8,0x0E3FF0,0x0E1FE0,0x070FC0,0x038780,0x00FF00,0x000000,0x000000,0x000000,0x000000}, // SMUDGE
{0x000000,0x000000,0x000000,0x006000,0x00F000,0x01F800,0x03FC00,0x07FE00,0x0FFF00,0x1FFF80,0x1FFF80,0x0FFF00,0x07FE70,0x03FCF8,0x01F9FC,0x00F3F8,0x0067F0,0x000FE0,0x000FC0,0x0FFF80,0x000000,0x000000,0x000000,0x000000}, // ERASER
{0x000000,0x000000,0x000000,0x000000,0x0001C0,0x07B1C0,0x0FF1C0,0x0FC300,0x0FC300,0x0FC030,0x078030,0x003180,0x0033C0,0x0183C0,0x03C180,0x03C000,0x018000,0x000700,0x000700,0x000700,0x000000,0x000000,0x000000,0x000000}, // SPRAY
{0x000000,0x000000,0x000080,0x0001C0,0x000380,0x000780,0x000FC0,0x001CE0,0x003870,0x007038,0x00E01C,0x01C00E,0x03FFFE,0x07FFFC,0x0FFFF8,0x00FFF0,0x107FE0,0x303FC0,0x381F80,0x380F00,0x380600,0x100000,0x000000,0x000000}, // BUCKET
{0x000000,0x020000,0x060000,0x0F0800,0x1F9C00,0x3FFC00,0x7FFE00,0x3FFC00,0x1FF800,0x0FF800,0x07FC00,0x0FCE00,0x1FE700,0x1F7380,0x0E39C0,0x041CE0,0x000FF0,0x0007F8,0x0003FC,0x0001FC,0x0000FC,0x00007C,0x00000C,0x000000}, // PICKER
{0x000000,0x000300,0x200780,0x600780,0x6000C0,0x6000E0,0x6001F0,0x6003F0,0x2007F8,0x201FCC,0x303F8E,0x11FE0E,0x18FC0C,0x187000,0x0C7000,0x062000,0x030000,0x038000,0x00C000,0x007000,0x001F80,0x0003FC,0x000000,0x000000}, // TEXT
{0x000000,0x000000,0x000000,0x180000,0x3C0000,0x1E0000,0x0F0000,0x078000,0x03C000,0x01E000,0x00F000,0x007800,0x003C00,0x001E00,0x000F00,0x000780,0x0003C0,0x0001E0,0x0000F0,0x000078,0x000038,0x000010,0x000000,0x000000}, // LINE
{0x000000,0x7FFFFE,0x7FFFFE,0x7FFFFE,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x7FFFFE,0x7FFFFE,0x7FFFFE,0x000000}, // RECT
{0x000000,0x007E00,0x03FFC0,0x07FFE0,0x0F81F0,0x1E0078,0x3C003C,0x38001C,0x38001C,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x70000E,0x38001C,0x38001C,0x3C003C,0x1E0078,0x0F81F0,0x07FFE0,0x03FFC0,0x007E00,0x000000}, // ELLIPSE
{0x000000,0x000000,0x3E0000,0x3E0000,0x3E0000,0x3E0000,0x3E0000,0x01F000,0x01F000,0x01F000,0x01F000,0x01F000,0x000F80,0x000F80,0x000F80,0x000F80,0x000F80,0x00007C,0x00007C,0x00007C,0x00007C,0x00007C,0x000000,0x000000}, // PIXEL
{0x000000,0x000000,0x000000,0x1FFFC0,0x1FFF80,0x180000,0x180018,0x180038,0x180078,0x1801F0,0x1803C0,0x180780,0x180F00,0x180C00,0x183000,0x183000,0x0F00C0,0x0700C0,0x0300C0,0x01FFC0,0x00FFC0,0x000000,0x000000,0x000000}, // I_LAYER
{0x000000,0x000000,0x000000,0x000000,0x0BFFF0,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0A0010,0x0BFFF0,0x080000,0x0FFFF0,0x000000,0x000000,0x000000,0x000000}, // I_HIDDEN
{0x000000,0x000000,0x000000,0x000200,0x000300,0x000380,0x007FC0,0x00FFC0,0x01C380,0x038300,0x070200,0x060000,0x060000,0x060000,0x060000,0x070000,0x038000,0x01C000,0x00FC00,0x007C00,0x000000,0x000000,0x000000,0x000000}, // I_UNDO
{0x000000,0x000000,0x000000,0x004000,0x00C000,0x01C000,0x03FE00,0x03FF00,0x01C380,0x00C1C0,0x0040E0,0x000060,0x000060,0x000060,0x000060,0x0000E0,0x0001C0,0x000380,0x003F00,0x003E00,0x000000,0x000000,0x000000,0x000000}, // I_REDO
{0x000000,0x000000,0x000000,0x000000,0x01FFF0,0x02E110,0x04E110,0x08E110,0x08E110,0x08FF10,0x080010,0x080010,0x09FF90,0x090090,0x090090,0x090090,0x090090,0x090090,0x090090,0x0FFFF0,0x000000,0x000000,0x000000,0x000000}, // I_SAVE
{0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x001FF8,0x001004,0x001404,0x061204,0x0E1304,0x0F11C4,0x1F90E4,0x1F9064,0x001004,0x001FFC,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000}, // I_SIZE
{0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000FF8,0x000FF8,0x020FF8,0x070FF8,0x070FF8,0x0F8FF8,0x0F8FF8,0x000FF8,0x000FF8,0x000FF8,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000,0x000000}, // I_OPACITY
{0x000000,0x007F00,0x03FFC0,0x07FFE0,0x0FC1F0,0x1FC3F8,0x3DE3BC,0x38E79C,0x38771E,0x707E0E,0x707E0E,0x7FFFFE,0x7FFFFE,0x707E0E,0x707E0E,0x38771C,0x38E79C,0x3DE3BC,0x1FC3F8,0x0FC1F0,0x07FFE0,0x03FFC0,0x007E00,0x000000}, // I_WHEEL
{0x000000,0x000000,0x000000,0x0003F0,0x0E0078,0x1F0038,0x1F0038,0x1F0078,0x0E0070,0x0000F0,0x0E01E0,0x1F03C0,0x1F0780,0x1F0700,0x0E0F00,0x000E00,0x0E1C00,0x1F1C00,0x1F1C00,0x1F1E00,0x0E0FF0,0x000180,0x000000,0x000000}, // I_STAB
{0x000000,0x000000,0x000004,0x00003C,0x0000FC,0x0003FC,0x000FFC,0x007FFC,0x01FFFC,0x07FFFC,0x1FFFFC,0x000000,0x000000,0x1FFFFC,0x07FFFC,0x01FFFC,0x003FFC,0x000FFC,0x0003FC,0x0000FC,0x00003C,0x000004,0x000000,0x000000}, // I_SYMV
{0x000000,0x000000,0x000000,0x002400,0x002400,0x006600,0x006600,0x00E700,0x00E700,0x00E700,0x01E780,0x01E780,0x03E7C0,0x03E7C0,0x07E7E0,0x07E7E0,0x0FE7F0,0x0FE7F0,0x0FE7F0,0x1FE7F8,0x1FE7F8,0x3FE7FC,0x000000,0x000000}  // I_SYMH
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
static void solidAt(int col, int row, int pal) { con->fontBgMap[row * 32 + col] = SOLID | (pal << 12); }
static void slider(int row, int value, int max) {
int n = (value * 12 + max - 1) / max;
for (int i = 0; i < 12; i++)
if (i < n) solidAt(13 + i, row, 3); else { at(13 + i, row); iprintf("-"); }
}
static void helpItem(int col, int row, const char *key, int icon) {
at(col, row + 1); iprintf("%s", key);
drawIcon(icon, col + 7, row, false);
}
static void hud(void) {
consoleClear();
if (keysHeld() & KEY_SELECT) {   // help: button + icon
helpItem(1, 0, "L/R", brush);      helpItem(1, 3, "A/B", I_SIZE);
helpItem(1, 6, "X", I_LAYER);      helpItem(1, 9, "Y", I_WHEEL);
helpItem(1, 12, "Left", I_UNDO);   helpItem(1, 15, "Right", I_REDO);
helpItem(1, 18, "START", I_SAVE);
at(1, 21); iprintf("Up/Down ZOOM");
at(16, 0); iprintf("\x1b[33mSELECT +\x1b[39m");
at(16, 2); iprintf("U/D   OPACITY");
at(16, 4); iprintf("Left  BLEND");
at(16, 6); iprintf("Right A-LOCK");
helpItem(16, 8, "L", I_STAB);
helpItem(16, 11, "R", I_SYMV);
helpItem(16, 14, "X", I_HIDDEN);
at(16, 17); iprintf("B     FLIP H");
at(16, 19); iprintf("Y     CLEAR");
at(16, 21); iprintf("START BMP");
return;
}
at(1, 0); iprintf("%d  %dx%d  %s", curSlot + 1, cw, ch, zoomName());
drawIcon(brush, 1, 2, true);
BG_PALETTE_SUB[14 * 16 + 14] = ink;
for (int i = 0; i < 9; i++) solidAt(5 + i % 3, 2 + i / 3, 14);
drawIcon(I_STAB, 1, 6, stab);
drawIcon(sym == 2 ? I_SYMH : I_SYMV, 5, 6, sym != 0);
drawIcon(I_SIZE, 9, 2, false);    slider(3, size, 100);
at(26, 3); iprintf("%dpx", size);
drawIcon(I_OPACITY, 9, 6, false); slider(7, opacity, 16);
at(26, 7); iprintf("%d%%", opacity * 100 / 16);
const char *mName[] = {"NRM", "MUL", "SCR"};
for (int l = 0; l < nl; l++) {   // newest on top, like Krita
int row = 10 + (nl - 1 - l) * 3;
drawIcon(visible[l] ? I_LAYER : I_HIDDEN, 2, row, l == cur);
at(6, row + 1); iprintf("%d %s%s", l + 1, mName[blendMode[l]], alphaLock[l] ? " [L]" : "");
if (l == cur) for (int x = 16; x < 30; x++) solidAt(x, row + 1, 3);
}
at(1, 23); iprintf("SELECT ?  (%s)", brushes[brush]);
}
// small toolbar over the drawing: 16x16 sprites
#define BAR 20
#define NSIDE 16   // two columns (8 rows); then undo, redo, new layer, and show button
static const int side[BAR] = {PEN, PENCIL, CRAYON, MARKER, SMUDGE, ERASER, SPRAY, PIXEL, BUCKET, PICKER,
TEXT, LINE, RECT, ELLIPSE, -1, -2, I_UNDO, I_REDO, -4, -3};   // -4: new layer
static u16 *barGfx[BAR];
static bool barOn = true;
static void barIcon(int slot, int icon) {   // -1 colour, -2 hide, -3 show
u16 *g = barGfx[slot];
for (int y = 0; y < 32; y++) for (int x = 0; x < 32; x++) {
int v = 0;
if (x < 18 && y < 18) {
int u = x - 1, w = y - 1;
bool on = false;
if (u >= 0 && u < 16 && w >= 0 && w < 16) {
if (icon >= 0) {
int p = u * 3 / 2, q = w * 3 / 2;
on = ((icons[icon][q] | icons[icon][q + 1]) >> p) & 3;
} else if (icon == -2) on = u > 3 && u < 12 && (abs(u - w) <= 1 || abs(u + w - 15) <= 1);
else if (icon == -3) on = u > 2 && u < 13 && (w == 4 || w == 8 || w == 12);
else if (icon == -4) on = u > 2 && u < 13 && w > 2 && w < 13 && (u == 7 || u == 8 || w == 7 || w == 8);
}
v = on ? 1 : 2;
if (icon == -1) v = x < 2 || y < 2 || x > 15 || y > 15 ? 2 : 3;
}
int i = ((y / 8) * 4 + x / 8) * 16 + (y % 8) * 2 + (x % 8) / 4, sh = (x % 4) * 4;
g[i] = (g[i] & ~(15 << sh)) | (v << sh);
}
}
static void barInit(void) {
vramSetBankE(VRAM_E_MAIN_SPRITE);
oamInit(&oamMain, SpriteMapping_1D_32, false);
for (int i = 0; i < BAR; i++) {
barGfx[i] = oamAllocateGfx(&oamMain, SpriteSize_32x32, SpriteColorFormat_16Color);
barIcon(i, side[i]);
}
SPRITE_PALETTE[1] = RGB15(25,25,25);
SPRITE_PALETTE[2] = RGB15(9,9,9);
SPRITE_PALETTE[17] = RGB15(31,31,31);
SPRITE_PALETTE[18] = RGB15(8,16,26);
}
static void barShow(bool on) {
SPRITE_PALETTE[3] = ink;
for (int i = 0; i < BAR; i++) {
bool show = on && (i == BAR - 1 ? !barOn : barOn);
int x = i < NSIDE ? (i % 2) * 22 + 1 : i == BAR - 1 ? 1 : 190 + (i - NSIDE) * 22;
int y = i < NSIDE ? (i / 2) * 22 + 1 : 173;
oamSet(&oamMain, i, x, y, 0, i < NSIDE && side[i] == brush, SpriteSize_32x32,
SpriteColorFormat_16Color, barGfx[i], -1, false, !show, false, false, false);
}
oamUpdate(&oamMain);
}
static bool onBar(int x, int y) {
if (!barOn) return x < 22 && y >= 170;
return (x < 44 && y < 176) || (y >= 170 && x >= 188);
}
static u16 rgb332(int r, int g, int b) {
r = (r * 7 + 15) / 31; g = (g * 7 + 15) / 31; b = (b * 3 + 15) / 31;
return RGB15(r * 31 / 7, g * 31 / 7, b * 31 / 3);
}
static u16 hsv(int h, int s, int v) {   // h 0..1023, s and v 0..31
int h6 = h * 6, sec = h6 / 1024 % 6, f = h6 % 1024 * 31 / 1023, c[3], d = 31 - f;
c[0] = sec == 0 || sec == 5 ? 31 : sec == 1 ? d : sec == 4 ? f : 0;
c[1] = sec == 1 || sec == 2 ? 31 : sec == 0 ? f : sec == 3 ? d : 0;
c[2] = sec == 3 || sec == 4 ? 31 : sec == 2 ? f : sec == 5 ? d : 0;
for (int i = 0; i < 3; i++) c[i] = v * (31 - s * (31 - c[i]) / 31) / 31;
return rgb332(c[0], c[1], c[2]) | BIT(15);
}
static void box(int x0, int y0, int w, int h, u16 c) {
for (int y = y0; y < y0 + h; y++) for (int x = x0; x < x0 + w; x++) vram[y * W + x] = c | BIT(15);
}
static int hueAt(int dx, int dy) {
int sum = abs(dx) + abs(dy), t = sum ? dy * 256 / sum : 0;
return (dx >= 0 ? (dy >= 0 ? t : 1024 + t) : 512 - t) & 1023;
}
static void wheel(void) {
static int h = 0, sa = 31, va = 31;
barShow(false);
int z = zoom, x0 = ox, y0 = oy, part = 0;
bool redraw = true;
zoom = 256; ox = oy = 0; bgSetScale(bg, 256, 256); bgSetScroll(bg, 0, 0); bgUpdate();
box(0, 0, SW, SH, RGB15(9,9,9));
for (int y = 0; y < 192; y++) for (int x = 0; x < 192; x++) {
int dx = x - 96, dy = y - 96, d = dx * dx + dy * dy;
if (d <= 92 * 92 && d >= 72 * 72) vram[y * W + x] = hsv(hueAt(dx, dy), 31, 31);
}
box(200, 56, 48, 32, ink);                       // current colour
box(200, 128, 48, 26, RGB15(8,16,26));           // OK
box(200, 162, 48, 26, RGB15(20,6,6));            // cancel
for (int i = -7; i <= 7; i++) {
box(224 + i, 175 + i, 2, 1, RGB15(31,31,31)); box(224 + i, 175 - i, 2, 1, RGB15(31,31,31));
if (i < 0) box(219 + i, 141 + i, 1, 3, RGB15(31,31,31));
box(219 + i + 7, 141 - i - 7, 1, 3, RGB15(31,31,31));
}
while ((keysHeld() & KEY_TOUCH) && pmMainLoop()) { swiWaitForVBlank(); scanKeys(); }
int frames = 0;
bool ok = false;
while (pmMainLoop()) {
if (redraw) {
for (int y = 0; y < 100; y++) for (int x = 0; x < 100; x++)
vram[(46 + y) * W + 46 + x] = hsv(h, x * 31 / 99, 31 - y * 31 / 99);
int mx = 46 + sa * 99 / 31, my = 46 + (31 - va) * 99 / 31;
box(mx - 3, my - 3, 7, 7, RGB15(0,0,0)); box(mx - 2, my - 2, 5, 5, RGB15(31,31,31));
box(mx - 1, my - 1, 3, 3, hsv(h, sa, va));
box(200, 24, 48, 32, hsv(h, sa, va));    // new colour
redraw = false;
}
swiWaitForVBlank();
scanKeys();
if (keysDown() & KEY_B) break;
if (keysDown() & KEY_A) { ok = true; break; }
if (!(keysHeld() & KEY_TOUCH)) { frames = part = 0; continue; }
if (++frames < 2) continue;
touchPosition p;
touchRead(&p);
int dx = p.px - 96, dy = p.py - 96, d = dx * dx + dy * dy;
if (frames == 2) {
if (p.px >= 196 && p.py >= 128) { ok = p.py < 158; break; }
part = d >= 68 * 68 && d <= 96 * 96 ? 1 : p.px >= 42 && p.px < 150 && p.py >= 42 && p.py < 150 ? 2 : 0;
}
if (part == 1) { h = hueAt(dx, dy); redraw = true; }
if (part == 2) {
int a = p.px - 46, b = p.py - 46;
a = a < 0 ? 0 : a > 99 ? 99 : a; b = b < 0 ? 0 : b > 99 ? 99 : b;
sa = a * 31 / 99; va = 31 - b * 31 / 99; redraw = true;
}
}
if (ok) { ink = hsv(h, sa, va) & 0x7FFF; picked = true; }
while ((keysHeld() & KEY_TOUCH) && pmMainLoop()) { swiWaitForVBlank(); scanKeys(); }
zoom = z; ox = x0; oy = y0; view();
refreshAll();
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
Algo deu errado e uma resposta de IA não foi gerada.
