// Mini app de desenho para Nintendo DS (libnds)
#include <nds.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define W 256
#define H 192

enum { CANETA, LAPIS, GIZ, MARCA, BORRACHA, NPINCEIS };
static const char *nomes[] = {"Caneta", "Lapis", "Giz de cera", "Marca-texto", "Borracha"};
static const char *nomesCor[] = {"Preto", "Vermelho", "Azul", "Verde", "Amarelo", "Rosa", "Laranja", "Roxo"};
static const u16 cores[] = {
    RGB15(0,0,0), RGB15(28,3,3), RGB15(3,8,28), RGB15(3,22,6),
    RGB15(31,29,0), RGB15(31,10,22), RGB15(31,17,0), RGB15(18,4,26)
};

static u16 tela[W * H], copia[W * H];
static u8 marcado[W * H];   // evita que o marca-texto escureca no mesmo traco
static u16 *vram;
static int pincel = CANETA, cor = 0, tam = 2;

static void poe(int i, u16 c) { tela[i] = vram[i] = c | BIT(15); }

// mistura a cor s sobre d; a vai de 0 a 16
static u16 mistura(u16 d, u16 s, int a) {
    int r = ((d & 31) * (16 - a) + (s & 31) * a) / 16;
    int g = (((d >> 5) & 31) * (16 - a) + ((s >> 5) & 31) * a) / 16;
    int b = (((d >> 10) & 31) * (16 - a) + ((s >> 10) & 31) * a) / 16;
    return RGB15(r, g, b);
}

// multiplica, como tinta transparente
static u16 marca(u16 d, u16 s) {
    int r = (d & 31) * (((s & 31) + 31) / 2) / 31;
    int g = ((d >> 5) & 31) * ((((s >> 5) & 31) + 31) / 2) / 31;
    int b = ((d >> 10) & 31) * ((((s >> 10) & 31) + 31) / 2) / 31;
    return RGB15(r, g, b);
}

// textura fixa do "papel", de 0 a 15
static int papel(int x, int y) {
    u32 n = x * 374761393u + y * 668265263u;
    n = (n ^ (n >> 13)) * 1274126177u;
    return (n >> 28) & 15;
}

static void carimbo(int cx, int cy) {
    int rx = tam, ry = tam;
    if (pincel == LAPIS) rx = ry = tam / 2;
    if (pincel == GIZ) rx = ry = tam + 2;
    if (pincel == MARCA) { rx = tam; ry = tam * 2 + 2; }   // ponta chata
    if (pincel == BORRACHA) rx = ry = tam * 2;

    for (int y = -ry; y <= ry; y++) {
        for (int x = -rx; x <= rx; x++) {
            int px = cx + x, py = cy + y;
            if (px < 0 || px >= W || py < 0 || py >= H) continue;
            if (pincel != MARCA && x * x + y * y > rx * rx + rx) continue;
            int i = py * W + px;
            switch (pincel) {
                case CANETA:
                    poe(i, cores[cor]);
                    break;
                case LAPIS:
                    if (rand() % 3 == 0) poe(i, mistura(tela[i], cores[cor], 9));
                    break;
                case GIZ:
                    if (papel(px, py) > 5) poe(i, mistura(tela[i], cores[cor], 13));
                    break;
                case MARCA:
                    if (!marcado[i]) { marcado[i] = 1; poe(i, marca(tela[i], cores[cor])); }
                    break;
                case BORRACHA:
                    poe(i, RGB15(31,31,31));
                    break;
            }
        }
    }
}

static void linha(int x0, int y0, int x1, int y1) {
    int dx = x1 - x0, dy = y1 - y0;
    int n = abs(dx) > abs(dy) ? abs(dx) : abs(dy);
    for (int i = 1; i <= n; i++) carimbo(x0 + dx * i / n, y0 + dy * i / n);
}

static void limpa(void) {
    for (int i = 0; i < W * H; i++) poe(i, RGB15(31,31,31));
}

static void mostra(void) {
    consoleClear();
    iprintf("\n  MINI DESENHO DS\n\n");
    iprintf("  Pincel: %s\n", nomes[pincel]);
    iprintf("  Cor:    %s\n", nomesCor[cor]);
    iprintf("  Tamanho: %d\n\n", tam);
    iprintf("  Esq/Dir   trocar pincel\n");
    iprintf("  Cima/Baixo tamanho\n");
    iprintf("  A         trocar cor\n");
    iprintf("  B         desfazer/refazer\n");
    iprintf("  SELECT    limpar tudo\n");
}

int main(void) {
    videoSetMode(MODE_5_2D);
    vramSetBankA(VRAM_A_MAIN_BG);
    lcdMainOnBottom();      // desenho na tela de toque
    consoleDemoInit();      // menu na tela de cima
    int bg = bgInit(3, BgType_Bmp16, BgSize_B16_256x256, 0, 0);
    vram = bgGetGfxPtr(bg);

    limpa();
    memcpy(copia, tela, sizeof(tela));
    mostra();

    int ax = 0, ay = 0;
    bool desenhando = false;

    while (pmMainLoop()) {
        swiWaitForVBlank();
        scanKeys();
        int k = keysDown();

        if (k & KEY_RIGHT) pincel = (pincel + 1) % NPINCEIS;
        if (k & KEY_LEFT)  pincel = (pincel + NPINCEIS - 1) % NPINCEIS;
        if (k & KEY_UP && tam < 8) tam++;
        if (k & KEY_DOWN && tam > 1) tam--;
        if (k & KEY_A) cor = (cor + 1) % 8;
        if (k & KEY_B) {
            for (int i = 0; i < W * H; i++) {
                u16 t = tela[i];
                poe(i, copia[i]);
                copia[i] = t;
            }
        }
        if (k & KEY_SELECT) { memcpy(copia, tela, sizeof(tela)); limpa(); }
        if (k) mostra();

        if (keysHeld() & KEY_TOUCH) {
            touchPosition p;
            touchRead(&p);
            if (!desenhando) {
                memcpy(copia, tela, sizeof(tela));
                memset(marcado, 0, sizeof(marcado));
                carimbo(p.px, p.py);
                desenhando = true;
            } else {
                linha(ax, ay, p.px, p.py);
            }
            ax = p.px;
            ay = p.py;
        } else {
            desenhando = false;
        }
    }
    return 0;
}
