// Krita DS - unofficial, not based on Krita's source code
#include <nds.h>
#include <fat.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define W 256
#define H 192
#define N (W * H)
#define NL 3
#define WHITE (RGB15(31,31,31) | BIT(15))

enum { PEN, PENCIL, CRAYON, MARKER, ERASER, NB };
static const char *brushes[] = {"Pen", "Pencil", "Crayon", "Highlighter", "Eraser"};
static const char *colorNames[] = {"Black", "Red", "Blue", "Green", "Yellow", "Pink", "Orange", "Purple"};
static const u16 colors[] = {
    RGB15(0,0,0), RGB15(28,3,3), RGB15(3,8,28), RGB15(3,22,6),
    RGB15(31,29,0), RGB15(31,10,22), RGB15(31,17,0), RGB15(18,4,26)
};

static u16 layer[NL][N], backup[N];   // 0 = transparent
static u8 mask[N], visible[NL];
static u16 *vram;
static int bg, brush, color, size = 2, cur, undoLayer, zoom = 1, ox, oy, step = 16;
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
        u16 *p = &layer[cur][i], c = colors[color];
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
    int mx = W - W / zoom, my = H - H / zoom;
    ox = ox < 0 ? 0 : ox > mx ? mx : ox;
    oy = oy < 0 ? 0 : oy > my ? my : oy;
    bgSetScale(bg, 256 / zoom, 256 / zoom);
    bgSetScroll(bg, ox, oy);
    bgUpdate();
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
    iprintf("\n  KRITA DS\n\n  Brush: %s\n  Color: %s\n  Size:  %d\n", brushes[brush], colorNames[color], size);
    iprintf("  Layer: %d/%d %s\n  Zoom:  %dx\n\n", cur + 1, NL, visible[cur] ? "" : "(hidden)", zoom);
    iprintf("  Left/Right  brush\n  Up/Down     size\n  A  color    B  undo\n");
    iprintf("  X  layer    Y  show/hide\n  L  zoom     R+pad  move\n");
    iprintf("  SELECT      clear layer\n  START       save and exit\n");
}

static void editor(int slot) {
    int ax = 0, ay = 0;
    bool drawing = false;
    cur = undoLayer = ox = oy = 0;
    zoom = 1;
    memcpy(backup, layer[0], sizeof(backup));
    refreshAll(); view(); hud();
    while (pmMainLoop()) {
        swiWaitForVBlank();
        scanKeys();
        int k = keysDown(), held = keysHeld();
        if (k & KEY_START) {
            if (sdOk && fileIO(slot, true)) return;
            const char *o[] = {"Keep drawing", "Exit without saving"};
            if (menu("Could not save!", o, 2) == 1) return;
            hud();
            continue;
        }
        if (held & KEY_R) {
            if (k & KEY_LEFT) ox -= step;
            if (k & KEY_RIGHT) ox += step;
            if (k & KEY_UP) oy -= step;
            if (k & KEY_DOWN) oy += step;
        } else {
            if (k & KEY_RIGHT) brush = (brush + 1) % NB;
            if (k & KEY_LEFT) brush = (brush + NB - 1) % NB;
            if (k & KEY_UP && size < 8) size++;
            if (k & KEY_DOWN && size > 1) size--;
        }
        if (k & KEY_L) zoom = zoom == 4 ? 1 : zoom * 2;
        if (k & KEY_A) color = (color + 1) % 8;
        if (k & KEY_X) cur = (cur + 1) % NL;
        if (k & KEY_Y) { visible[cur] = !visible[cur]; refreshAll(); }
        if (k & KEY_B) {
            for (int i = 0; i < N; i++) {
                u16 t = layer[undoLayer][i];
                layer[undoLayer][i] = backup[i];
                backup[i] = t;
            }
            refreshAll();
        }
        if (k & KEY_SELECT) {
            undoLayer = cur;
            memcpy(backup, layer[cur], sizeof(backup));
            memset(layer[cur], 0, sizeof(backup));
            refreshAll();
        }
        if (k) { view(); hud(); }

        if ((held & KEY_TOUCH) && visible[cur]) {
            touchPosition p;
            touchRead(&p);
            int x = ox + p.px / zoom, y = oy + p.py / zoom;
            if (!drawing) {
                undoLayer = cur;
                memcpy(backup, layer[cur], sizeof(backup));
                memset(mask, 0, sizeof(mask));
                stamp(x, y);
                drawing = true;
            } else stroke(ax, ay, x, y);
            ax = x; ay = y;
        } else drawing = false;
    }
}

int main(void) {
    videoSetMode(MODE_5_2D);
    vramSetBankA(VRAM_A_MAIN_BG);
    lcdMainOnBottom();
    consoleDemoInit();
    bg = bgInit(3, BgType_Bmp16, BgSize_B16_256x256, 0, 0);
    vram = bgGetGfxPtr(bg);
    sdOk = fatInitDefault();

    const char *main_[] = {"Create file", "Open file", "Delete file", "Options"};
    while (pmMainLoop()) {
        blank(); refreshAll();
        zoom = 1; ox = oy = 0; view();
        int m = menu("KRITA DS", main_, 4);
        if (m == 3) {
            const char *o[] = {"Move step: 8", "Move step: 16", "Move step: 32"};
            int s = menu("OPTIONS", o, 3);
            if (s >= 0) step = 8 << s;
            continue;
        }
        if (m < 0) continue;
        if (!sdOk) {
            message("No SD card: cannot save");
            if (m == 0) editor(0);
            continue;
        }
        int slot = pickSlot(main_[m]);
        if (slot < 0) continue;
        char path[32];
        bool used = exists(slot, path);
        const char *yn[] = {"No", "Yes"};
        if (m == 0) {
            if (used && menu("Overwrite this file?", yn, 2) != 1) continue;
            editor(slot);
        } else if (!used) {
            message("This file is empty");
        } else if (m == 1) {
            if (fileIO(slot, false)) editor(slot);
            else message("Could not open");
        } else if (menu("Delete this file?", yn, 2) == 1) {
            message(remove(path) == 0 ? "File deleted" : "Could not delete");
        }
    }
    return 0;
}
