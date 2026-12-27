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
#define NL 3
#define WHITE (RGB15(31,31,31) | BIT(15))

enum { PEN, PENCIL, CRAYON, MARKER, ERASER, SPRAY, BUCKET, PICKER, NB };
static const char *brushes[] = {"Pen", "Pencil", "Crayon", "Highlighter", "Eraser", "Airbrush", "Bucket", "Eyedropper"};
static const char *colorNames[] = {"Black", "Red", "Blue", "Green", "Yellow", "Pink", "Orange", "Purple"};
static const u16 colors[] = {
    RGB15(0,0,0), RGB15(28,3,3), RGB15(3,8,28), RGB15(3,22,6),
    RGB15(31,29,0), RGB15(31,10,22), RGB15(31,17,0), RGB15(18,4,26)
};

static u16 layer[NL][N], backup[N];   // 0 = transparent
static u8 mask[N], visible[NL];
static u16 *vram;
static u16 ink = 0;           // current color
static bool picked;
static int stack[N];
static int bg, brush, color, size = 2, cur, undoLayer, zoom = 256, ox, oy, step = 16;
static bool sdOk;

// color seen at pixel i, looking from layer "top" downwards
static u16 seen(int i, int top) {
    for (int l = top; l >= 0; l--)
        if (visible[l] && layer[l][i]) return layer[l][i];
    return WHITE;
}
static void refresh(int i) { vram[i] = seen(i, NL - 1); }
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

static void spray(int cx, int cy) {
    int r = size * 4;
    for (int n = 0; n < size * 4; n++) {
        int x = rand() % (2 * r + 1) - r, y = rand() % (2 * r + 1) - r;
        int px = cx + x, py = cy + y;
        if (x * x + y * y > r * r || px < 0 || px >= W || py < 0 || py >= H) continue;
        int i = py * W + px;
        layer[cur][i] = mix(seen(i, cur), ink, 10) | BIT(15);
        refresh(i);
    }
}

static void push(int i, u16 target, int *top) {
    if (!mask[i] && seen(i, cur) == target) { mask[i] = 1; stack[(*top)++] = i; }
}
static void bucket(int x, int y) {
    int top = 0;
    u16 target = seen(y * W + x, cur);
    memset(mask, 0, sizeof(mask));
    push(y * W + x, target, &top);
    while (top) {
        int i = stack[--top];
        layer[cur][i] = ink | BIT(15);
        refresh(i);
        if (i % W > 0) push(i - 1, target, &top);
        if (i % W < W - 1) push(i + 1, target, &top);
        if (i >= W) push(i - W, target, &top);
        if (i < N - W) push(i + W, target, &top);
    }
}

// saves what is on screen as a 24-bit BMP
static bool exportBMP(int slot) {
    char path[32];
    sprintf(path, "/kritads%d.bmp", slot + 1);
    FILE *f = fopen(path, "wb");
    if (!f) return false;
    u8 h[54] = {'B', 'M'}, row[W * 3];
    u32 bytes = 54 + N * 3;
    memcpy(h + 2, &bytes, 4);
    h[10] = 54; h[14] = 40; h[18] = W & 255; h[19] = W >> 8; h[22] = H & 255; h[23] = H >> 8; h[26] = 1; h[28] = 24;
    bool ok = fwrite(h, 1, 54, f) == 54;
    for (int y = H - 1; y >= 0 && ok; y--) {
        for (int x = 0; x < W; x++) {
            u16 c = seen(y * W + x, NL - 1);
            row[x * 3] = ((c >> 10) & 31) * 255 / 31;
            row[x * 3 + 1] = ((c >> 5) & 31) * 255 / 31;
            row[x * 3 + 2] = (c & 31) * 255 / 31;
        }
        ok = fwrite(row, 1, sizeof(row), f) == sizeof(row);
    }
    return fclose(f) == 0 && ok;
}

static void stamp(int cx, int cy) {
    int rx = size, ry = size;
    if (brush == PENCIL) rx = ry = size / 2;
    if (brush == CRAYON) rx = ry = size + 2;
    if (brush == MARKER) ry = size * 2 + 2;
    if (brush == ERASER) rx = ry = size * 2;
    for (int y = -ry; y <= ry; y++) for (int x = -rx; x <= rx; x++) {
        int px = cx + x, py = cy + y;
        if (px < 0 || px >= W || py < 0 || py >= H) continue;
        if (brush != MARKER && x * x + y * y > rx * rx + rx) continue;
        int i = py * W + px;
        u16 *p = &layer[cur][i], c = ink;
        if (brush == PEN) *p = c | BIT(15);
        else if (brush == PENCIL) { if (rand() % 3 == 0) *p = mix(seen(i, cur), c, 9) | BIT(15); }
        else if (brush == CRAYON) { if (paper(px, py) > 5) *p = mix(seen(i, cur), c, 13) | BIT(15); }
        else if (brush == MARKER) { if (!mask[i]) { mask[i] = 1; *p = multiply(seen(i, cur), c) | BIT(15); } }
        else *p = 0;
        refresh(i);
    }
}
static void stroke(int x0, int y0, int x1, int y1) {
    int dx = x1 - x0, dy = y1 - y0;
    int n = abs(dx) > abs(dy) ? abs(dx) : abs(dy);
    for (int i = 1; i <= n; i++) stamp(x0 + dx * i / n, y0 + dy * i / n);
}

static void view(void) {
    int vw = SW * zoom / 256, vh = SH * zoom / 256;   // board area on screen
    if (vw >= W) ox = (W - vw) / 2;                    // centered, with border
    else ox = ox < 0 ? 0 : ox > W - vw ? W - vw : ox;
    if (vh >= H) oy = (H - vh) / 2;
    else oy = oy < 0 ? 0 : oy > H - vh ? H - vh : oy;
    bgSetScale(bg, zoom, zoom);
    bgSetScroll(bg, ox, oy);
    bgUpdate();
}
static const char *zoomName(void) {
    return zoom == 640 ? "0.4x" : zoom == 256 ? "1x" : zoom == 128 ? "2x" : "4x";
}

// simple menu: returns the chosen item, or -1 with B
static int menu(const char *title, const char *const *items, int n) {
    int s = 0;
    while (pmMainLoop()) {
        consoleClear();
        iprintf("\n  %s\n\n", title);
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
    size_t a, b;
    if (save) {
        a = fwrite(visible, 1, NL, f);
        b = fwrite(layer, 1, sizeof(layer), f);
    } else {
        a = fread(visible, 1, NL, f);
        b = fread(layer, 1, sizeof(layer), f);
    }
    bool ok = a == NL && b == sizeof(layer);
    return fclose(f) == 0 && ok;
}
static void blank(void) {
    memset(layer, 0, sizeof(layer));
    memset(visible, 1, NL);
}

static void hud(void) {
    consoleClear();
    iprintf("\n  KRITA DS v0.3.23\n\n  Brush: %s\n  Color: %s\n  Size:  %d\n", brushes[brush], picked ? "Picked" : colorNames[color], size);
    iprintf("  Layer: %d/%d %s\n  Zoom:  %s\n\n", cur + 1, NL, visible[cur] ? "" : "(hidden)", zoomName());
    iprintf("  L/R     brush\n  A/B     size +/-\n  Left    undo\n  Right   redo\n");
    iprintf("  Up/Down zoom\n  X       layer\n  Y       color wheel\n  START   save and exit\n");
    iprintf("\n SELECT +\n  pad     move\n  X       show/hide\n  Y       clear layer\n  START   export");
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
static void wheel(void) {
    int z = zoom, x0 = ox, y0 = oy;
    zoom = 256; ox = oy = 0; view();
    for (int y = 0; y < SH; y++) for (int x = 0; x < SW; x++) {
        u16 c = wheelAt(x, y);
        vram[y * W + x] = c ? c : (RGB15(24,24,24) | BIT(15));
    }
    consoleClear();
    iprintf("\n  COLOR WHEEL\n\n  Touch a color\n  B: back\n");
    while (pmMainLoop()) {
        swiWaitForVBlank();
        scanKeys();
        if (keysDown() & KEY_B) break;
        if (keysDown() & KEY_TOUCH) {
            touchPosition p;
            touchRead(&p);
            u16 c = wheelAt(p.px, p.py);
            if (c) { ink = c & 0x7FFF; picked = true; break; }
        }
    }
    while ((keysHeld() & KEY_TOUCH) && pmMainLoop()) { swiWaitForVBlank(); scanKeys(); }
    zoom = z; ox = x0; oy = y0; view();
    refreshAll();
}

static void editor(int slot) {
    int ax = 0, ay = 0;
    bool drawing = false, undone = false;
    int lx = W / 2, ly = H / 2;   // last touched point
    cur = undoLayer = ox = oy = 0;
    zoom = 640;   // start showing the whole board
    memcpy(backup, layer[0], sizeof(backup));
    refreshAll(); view(); hud();
    while (pmMainLoop()) {
        swiWaitForVBlank();
        scanKeys();
        int k = keysDown(), held = keysHeld();
        bool sel = held & KEY_SELECT;
        if ((k & KEY_START) && sel) {
            message(sdOk && exportBMP(slot) ? "Image exported!" : "Export failed");
        } else if (k & KEY_START) {
            if (sdOk && fileIO(slot, true)) return;
            const char *o[] = {"Keep drawing", "Exit without saving"};
            if (menu("Could not save!", o, 2) == 1) return;
            hud();
            continue;
        }
        bool swap = false;
        if (sel) {   // SELECT + button
            if (k & KEY_LEFT) ox -= step;
            if (k & KEY_RIGHT) ox += step;
            if (k & KEY_UP) oy -= step;
            if (k & KEY_DOWN) oy += step;
            if (k & KEY_X) { visible[cur] = !visible[cur]; refreshAll(); }
            if (k & KEY_Y) {
                undoLayer = cur; undone = false;
                memcpy(backup, layer[cur], sizeof(backup));
                memset(layer[cur], 0, sizeof(backup));
                refreshAll();
            }
        } else {
            if ((k & KEY_LEFT) && !undone) { swap = true; undone = true; }
            else if ((k & KEY_RIGHT) && undone) { swap = true; undone = false; }
            int z = zoom;
            if (k & KEY_UP) z = zoom == 640 ? 256 : zoom == 256 ? 128 : 64;
            if (k & KEY_DOWN) z = zoom == 64 ? 128 : zoom == 128 ? 256 : 640;
            if (z != zoom) {
                zoom = z;
                ox = lx - SW * zoom / 512;
                oy = ly - SH * zoom / 512;
            }
            if (k & KEY_X) cur = (cur + 1) % NL;
            if (k & KEY_Y) wheel();
            if (k & KEY_L) brush = (brush + NB - 1) % NB;
            if (k & KEY_R) brush = (brush + 1) % NB;
            if ((k & KEY_A) && size < 8) size++;
            if ((k & KEY_B) && size > 1) size--;
        }
        if (swap) {
            for (int i = 0; i < N; i++) {
                u16 t = layer[undoLayer][i];
                layer[undoLayer][i] = backup[i];
                backup[i] = t;
            }
            refreshAll();
        }
        if (k) { view(); hud(); }

        if ((held & KEY_TOUCH) && visible[cur]) {
            touchPosition p;
            touchRead(&p);
            int x = ox + p.px * zoom / 256, y = oy + p.py * zoom / 256;
            lx = x; ly = y;
            bool inside = x >= 0 && x < W && y >= 0 && y < H;
            if (brush == PICKER) {
                if (inside) { ink = seen(y * W + x, NL - 1) & 0x7FFF; picked = true; }
                if (!drawing) hud();
                drawing = true;
            } else {
                if (!drawing) {
                    undoLayer = cur; undone = false;
                    memcpy(backup, layer[cur], sizeof(backup));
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

int main(void) {
    videoSetMode(MODE_5_2D);
    vramSetBankA(VRAM_A_MAIN_BG_0x06000000);
    vramSetBankB(VRAM_B_MAIN_BG_0x06020000);
    vramSetBankD(VRAM_D_MAIN_BG_0x06040000);
    lcdMainOnBottom();
    consoleDemoInit();
    bg = bgInit(3, BgType_Bmp16, BgSize_B16_512x512, 0, 0);
    vram = bgGetGfxPtr(bg);
    BG_PALETTE[0] = RGB15(10,10,10);   // border color
    sdOk = fatInitDefault();

    const u16 *image = (const u16 *)kritadsBitmap;
    while (pmMainLoop()) {
        blank();
        zoom = 256; ox = oy = 0; view();
        for (int y = 0; y < SH; y++) for (int x = 0; x < SW; x++)
            vram[y * W + x] = image[y * SW + x] | BIT(15);
        consoleClear();
        iprintf("\n  KRITA DS v0.3.23\n\n  Touch an icon below\n\n");
        iprintf("  A: new file\n  X: view files\n  SELECT: options\n");
        iprintf("\n\n Note: this is not an official\n port and is not based on\n Krita's source code.\n");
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
                if (p.py >= 100) {   // the two icons
                    if (p.px < 100) m = 0;
                    else if (p.px >= 140) m = 1;
                }
            }
        }
        if (m == 3) {
            const char *o[] = {"Move step: 8", "Move step: 16", "Move step: 32"};
            int s = menu("OPTIONS", o, 3);
            if (s >= 0) step = 8 << s;
            continue;
        }
        if (!sdOk) {
            message("No SD card: cannot save");
            if (m == 0) editor(0);
            continue;
        }
        int slot = pickSlot(m == 0 ? "NEW FILE" : "VIEW FILES");
        if (slot < 0) continue;
        char path[32];
        bool used = exists(slot, path);
        const char *yn[] = {"No", "Yes"};
        if (m == 0) {
            if (used && menu("Overwrite this file?", yn, 2) != 1) continue;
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
