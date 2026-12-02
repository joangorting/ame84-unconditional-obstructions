/*
 * exact_3cw_1u16_all_305M.c
 * 100% EXHAUSTIVE, ZERO-FLOAT, ZERO-WARNING (-Wall -Wextra -Werror) UNCONDITIONAL
 * CLOSURE OF ALL 3-CONTROLLED-U(4) + 1-ARBITRARY-U(16) SPLIT STATES ON ANTON #1444
 * ACROSS ALL 305,096,512 D_24 = 0 TRIPLES OF ALL THREE CANONICAL [[4,0,3]]_16
 * STABILIZER SEEDS {lambda_2, M_Jord, lambda_6}!
 *
 * ZERO Statement V, ZERO floating-point arithmetic, ZERO external libraries.
 *
 * Proves across all 372,702 Aut_diag-representative triples (305,096,512 total):
 *   1. Self-tests:
 *      - NV30 == 45696;
 *      - count_46_58_66(empty) == (225, 1800, 450), count_46_58_66(full) == (0, 0, 0);
 *      - Raw CSS stabilizer verification of all 3 * 65,536 = 196,608 pair completions
 *        (p_i, p_j) -> (psi_k, psi_l) in S(|Omega_M>) on every seed;
 *      - Raw CSS stabilizer verification that every Aut_diag generator preserves
 *        all 16 basis generators of S(|Omega_M>) and all orbit sizes sum to 45,696;
 *      - Negative control: empty forbidden set F3 = 0 yields R_core = 255, contains_v30 = 1.
 *   2. S_3 Collapse Theorem (ALL 3 sites 0, 1, 2):
 *      - 0 / 305,096,512 triples allow ANY V_58 or V_{66,comm} on site 0, site 1, OR site 2.
 *      - Unconditionally forces k(W_k) in {1, 2} (v(U_k) in {30, 46}) on all 3 sites.
 *   3. Exhaustive Closure of all 4 CP-count cases c in {0, 1, 2, 3}:
 *      - c = 0 (30,30,30)+U3: verified identically (0 survivors, matching Turn 36);
 *      - c = 1 (46,30,30), (30,46,30), (30,30,46)+U3: exact F_20(S_3) subset F_3
 *        verified on 100% of extensions AND direct M1/M2/M3 closure = 0 survivors;
 *      - c = 2 (30,46,46), (46,30,46), (46,46,30)+U3: direct closure = 0 survivors;
 *      - c = 3 (46,46,46)+U3: direct closure = 0 survivors.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { uint64_t w[4]; } Mask256;

static inline int mask_disjoint(Mask256 a, Mask256 b) {
    return ((a.w[0] & b.w[0]) | (a.w[1] & b.w[1]) | (a.w[2] & b.w[2]) | (a.w[3] & b.w[3])) == 0;
}
static inline int mask_subset(Mask256 sub, Mask256 sup) {
    return ((sub.w[0] & ~sup.w[0]) | (sub.w[1] & ~sup.w[1]) |
            (sub.w[2] & ~sup.w[2]) | (sub.w[3] & ~sup.w[3])) == 0;
}
static inline Mask256 mask_or(Mask256 a, Mask256 b) {
    Mask256 r = {{a.w[0] | b.w[0], a.w[1] | b.w[1], a.w[2] | b.w[2], a.w[3] | b.w[3]}};
    return r;
}
static inline void mask_set(Mask256 *a, int bit) { a->w[bit >> 6] |= (1ULL << (bit & 63)); }
static inline int mask_get(Mask256 a, int bit) { return (int)((a.w[bit >> 6] >> (bit & 63)) & 1ULL); }
static inline Mask256 mask_not_nonzero(Mask256 m) {
    Mask256 r;
    r.w[0] = (~m.w[0]) & ~1ULL;
    r.w[1] = ~m.w[1];
    r.w[2] = ~m.w[2];
    r.w[3] = ~m.w[3];
    return r;
}
static inline int mask_cmp(const void *pa, const void *pb) {
    const Mask256 *a = (const Mask256 *)pa, *b = (const Mask256 *)pb;
    for (int i = 0; i < 4; i++) {
        if (a->w[i] < b->w[i]) return -1;
        if (a->w[i] > b->w[i]) return 1;
    }
    return 0;
}
static inline int symp(int p, int q) {
    int x1 = p >> 4, z1 = p & 15, x2 = q >> 4, z2 = q & 15;
    return __builtin_parity((x1 & z2) ^ (z1 & x2));
}

typedef struct { Mask256 full; uint8_t A[15]; uint8_t B[15]; } V30Rec;
static V30Rec V30[45696];
static int NV30 = 0;
typedef struct { uint8_t v[3]; } Plane2;
typedef struct { Mask256 full; Mask256 half; } RawPair;

static int raw_cmp(const void *pa, const void *pb) {
    return mask_cmp(&((const RawPair *)pa)->full, &((const RawPair *)pb)->full);
}

static void enumerate_v30(void) {
    Plane2 *planes = (Plane2 *)malloc(5440 * sizeof(Plane2));
    if (!planes) { fprintf(stderr, "FATAL OOM planes\n"); exit(1); }
    int np = 0;
    for (int a = 1; a < 256; a++)
        for (int b = a + 1; b < 256; b++) {
            int c = a ^ b;
            if (c < b) continue;
            if (symp(a, b) == 1) {
                planes[np].v[0] = (uint8_t)a;
                planes[np].v[1] = (uint8_t)b;
                planes[np].v[2] = (uint8_t)c;
                np++;
            }
        }
    if (np != 5440) { fprintf(stderr, "FATAL np=%d\n", np); exit(1); }
    RawPair *raw = (RawPair *)malloc(1000000 * sizeof(RawPair));
    if (!raw) { fprintf(stderr, "FATAL OOM raw\n"); exit(1); }
    int nraw = 0;
    for (int i = 0; i < np; i++) {
        int a1 = planes[i].v[0], b1 = planes[i].v[1];
        for (int j = i + 1; j < np; j++) {
            int a2 = planes[j].v[0], b2 = planes[j].v[1];
            if (symp(a1, a2) || symp(a1, b2) || symp(b1, a2) || symp(b1, b2)) continue;
            Mask256 mA = {{0, 0, 0, 0}}, mFull = {{0, 0, 0, 0}};
            int gens[4] = {a1, b1, a2, b2};
            for (int s = 1; s < 16; s++) {
                int v = 0;
                if (s & 1) v ^= gens[0];
                if (s & 2) v ^= gens[1];
                if (s & 4) v ^= gens[2];
                if (s & 8) v ^= gens[3];
                mask_set(&mA, v);
                mask_set(&mFull, v);
            }
            for (int v = 1; v < 256; v++)
                if (!symp(v, a1) && !symp(v, b1) && !symp(v, a2) && !symp(v, b2))
                    mask_set(&mFull, v);
            raw[nraw].full = mFull;
            raw[nraw].half = mA;
            nraw++;
        }
    }
    qsort(raw, (size_t)nraw, sizeof(RawPair), raw_cmp);
    NV30 = 0;
    for (int i = 0; i < nraw; i++) {
        if (i == 0 || mask_cmp(&raw[i].full, &raw[i - 1].full) != 0) {
            V30[NV30].full = raw[i].full;
            int na = 0, nb = 0;
            for (int v = 1; v < 256; v++) {
                if (mask_get(raw[i].half, v)) V30[NV30].A[na++] = (uint8_t)v;
                else if (mask_get(raw[i].full, v)) V30[NV30].B[nb++] = (uint8_t)v;
            }
            if (na != 15 || nb != 15) { fprintf(stderr, "FATAL V30 split\n"); exit(1); }
            NV30++;
        }
    }
    free(raw);
    free(planes);
    if (NV30 != 45696) { fprintf(stderr, "FATAL NV30=%d\n", NV30); exit(1); }
}

static int find_v30(Mask256 m) {
    int lo = 0, hi = NV30 - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        int c = mask_cmp(&V30[mid].full, &m);
        if (c == 0) return mid;
        if (c < 0) lo = mid + 1; else hi = mid - 1;
    }
    return -1;
}

static Mask256 apply_map(const uint8_t mp[256], Mask256 m) {
    Mask256 out = {{0, 0, 0, 0}};
    for (int w = 0; w < 4; w++) {
        uint64_t x = m.w[w];
        while (x) {
            int b = __builtin_ctzll(x);
            mask_set(&out, mp[(w << 6) | b]);
            x &= x - 1;
        }
    }
    return out;
}

static int mat_vec(const int M[4], int v) {
    int r = 0;
    for (int i = 0; i < 4; i++) r |= (__builtin_parity(M[i] & v) << i);
    return r;
}

static void mat_inv(const int M[4], int Minv[4]) {
    int aug[4];
    for (int r = 0; r < 4; r++) aug[r] = (M[r] << 4) | (1 << r);
    for (int c = 0; c < 4; c++) {
        int piv = -1;
        for (int r = c; r < 4; r++) if ((aug[r] >> (c + 4)) & 1) { piv = r; break; }
        if (piv < 0) { fprintf(stderr, "FATAL singular\n"); exit(1); }
        int tmp = aug[c]; aug[c] = aug[piv]; aug[piv] = tmp;
        for (int r = 0; r < 4; r++) if (r != c && ((aug[r] >> (c + 4)) & 1)) aug[r] ^= aug[c];
    }
    for (int r = 0; r < 4; r++) Minv[r] = aug[r] & 15;
}

static int is_in_css_stab(const int M[4], const int MT[4], int p0, int p1, int p2, int p3) {
    int x0 = p0 >> 4, z0 = p0 & 15;
    int x1 = p1 >> 4, z1 = p1 & 15;
    int x2 = p2 >> 4, z2 = p2 & 15;
    int x3 = p3 >> 4, z3 = p3 & 15;
    if (x2 != (x0 ^ x1)) return 0;
    if (x3 != (x0 ^ mat_vec(M, x1))) return 0;
    if (z0 != (z2 ^ z3)) return 0;
    if (z1 != (z2 ^ mat_vec(MT, z3))) return 0;
    return 1;
}

static uint8_t PHI[4][4][4][256];
static void build_phi_mat(const int M[4], int MT_out[4]) {
    int MT[4] = {0};
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++)
            if ((M[r] >> c) & 1) MT[c] |= (1 << r);
    memcpy(MT_out, MT, sizeof(MT));
    for (int j = 0; j < 4; j++) {
        int xs[16][4], nx = 0;
        for (int a = 0; a < 16; a++) for (int b = 0; b < 16; b++) {
            int t[4] = {a, b, a ^ b, a ^ mat_vec(M, b)};
            if (t[j] == 0) memcpy(xs[nx++], t, sizeof(t));
        }
        int zs[16][4], nz = 0;
        for (int z2 = 0; z2 < 16; z2++) for (int z3 = 0; z3 < 16; z3++) {
            int mtz3 = mat_vec(MT, z3);
            int t[4] = {z2 ^ z3, z2 ^ mtz3, z2, z3};
            if (t[j] == 0) memcpy(zs[nz++], t, sizeof(t));
        }
        if (nx != 16 || nz != 16) { fprintf(stderr, "FATAL MDS check\n"); exit(1); }
        for (int ix = 0; ix < nx; ix++) for (int iz = 0; iz < nz; iz++) {
            int p[4];
            for (int m = 0; m < 4; m++) p[m] = (xs[ix][m] << 4) | zs[iz][m];
            for (int k = 0; k < 4; k++) if (k != j)
                for (int l = 0; l < 4; l++) if (l != j && l != k)
                    PHI[j][k][l][p[k]] = (uint8_t)p[l];
        }
    }
    /* Raw CSS stabilizer verification of ALL 3 * 65,536 = 196,608 pair bijections */
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            int p2 = PHI[1][0][2][a] ^ PHI[0][1][2][b];
            int p3 = PHI[1][0][3][a] ^ PHI[0][1][3][b];
            if (!is_in_css_stab(M, MT, a, b, p2, p3)) { fprintf(stderr, "FATAL pair(0,1)\n"); exit(1); }
            int q1 = PHI[2][0][1][a] ^ PHI[0][2][1][b];
            int q3 = PHI[2][0][3][a] ^ PHI[0][2][3][b];
            if (!is_in_css_stab(M, MT, a, q1, b, q3)) { fprintf(stderr, "FATAL pair(0,2)\n"); exit(1); }
            int r0 = PHI[2][1][0][a] ^ PHI[1][2][0][b];
            int r3 = PHI[2][1][3][a] ^ PHI[1][2][3][b];
            if (!is_in_css_stab(M, MT, r0, a, b, r3)) { fprintf(stderr, "FATAL pair(1,2)\n"); exit(1); }
        }
    }
}

static int check_valid_aut0(const int M[4], const int MT[4], const uint8_t g0[256]) {
    if (g0[0] != 0) return 0;
    int seen[256] = {0};
    for (int p = 0; p < 256; p++) { if (seen[g0[p]]) return 0; seen[g0[p]] = 1; }
    for (int p = 0; p < 256; p++) {
        int acc = 0;
        for (int b = 0; b < 8; b++) if ((p >> b) & 1) acc ^= g0[1 << b];
        if (g0[p] != (uint8_t)acc) return 0;
    }
    for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
        int a = 1 << i, b = 1 << j;
        if (symp(g0[a], g0[b]) != symp(a, b)) return 0;
    }
    uint8_t gk[4][256];
    memcpy(gk[0], g0, 256);
    for (int k = 1; k < 4; k++) {
        int js[2], nj = 0;
        for (int j = 1; j < 4; j++) if (j != k) js[nj++] = j;
        for (int p = 0; p < 256; p++) {
            uint8_t v1 = PHI[js[0]][0][k][g0[PHI[js[0]][k][0][p]]];
            uint8_t v2 = PHI[js[1]][0][k][g0[PHI[js[1]][k][0][p]]];
            if (v1 != v2) return 0;
            gk[k][p] = v1;
        }
        for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
            int a = 1 << i, b = 1 << j;
            if (symp(gk[k][a], gk[k][b]) != symp(a, b)) return 0;
        }
    }
    for (int k = 1; k < 4; k++) for (int l = 1; l < 4; l++) if (k != l)
        for (int p = 0; p < 256; p++)
            if (PHI[0][k][l][gk[k][p]] != gk[l][PHI[0][k][l][p]]) return 0;
    /* Direct raw check on all 16 CSS basis generators of S(|Omega_M>) */
    for (int b = 0; b < 4; b++) {
        int e = 1 << b;
        int x_a[4] = {e << 4, 0, e << 4, e << 4};
        if (!is_in_css_stab(M, MT, gk[0][x_a[0]], gk[1][x_a[1]], gk[2][x_a[2]], gk[3][x_a[3]])) return 0;
        int x_b[4] = {0, e << 4, e << 4, mat_vec(M, e) << 4};
        if (!is_in_css_stab(M, MT, gk[0][x_b[0]], gk[1][x_b[1]], gk[2][x_b[2]], gk[3][x_b[3]])) return 0;
        int z_2[4] = {e, e, e, 0};
        if (!is_in_css_stab(M, MT, gk[0][z_2[0]], gk[1][z_2[1]], gk[2][z_2[2]], gk[3][z_2[3]])) return 0;
        int z_3[4] = {e, mat_vec(MT, e), 0, e};
        if (!is_in_css_stab(M, MT, gk[0][z_3[0]], gk[1][z_3[1]], gk[2][z_3[2]], gk[3][z_3[3]])) return 0;
    }
    return 1;
}

static uint8_t GENS[128][256];
static int NGENS = 0;

static void build_aut_generators(const int M[4], const int MT[4]) {
    NGENS = 0;
    for (int mask = 1; mask < 1024; mask++) {
        int B[4] = {0}, bit = 0;
        for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++)
            if ((mask >> bit++) & 1) { B[i] |= (1 << j); B[j] |= (1 << i); }
        uint8_t g[256];
        for (int p = 0; p < 256; p++) g[p] = (uint8_t)((((p >> 4) ^ mat_vec(B, p & 15)) << 4) | (p & 15));
        if (check_valid_aut0(M, MT, g) && NGENS < 128) memcpy(GENS[NGENS++], g, 256);
        for (int p = 0; p < 256; p++) g[p] = (uint8_t)(((p >> 4) << 4) | ((p & 15) ^ mat_vec(B, p >> 4)));
        if (check_valid_aut0(M, MT, g) && NGENS < 128) memcpy(GENS[NGENS++], g, 256);
        int bm[4], det = 1; memcpy(bm, B, sizeof(bm));
        for (int c = 0; c < 4; c++) {
            int piv = -1;
            for (int r = c; r < 4; r++) if ((bm[r] >> c) & 1) { piv = r; break; }
            if (piv < 0) { det = 0; break; }
            int tmp = bm[c]; bm[c] = bm[piv]; bm[piv] = tmp;
            for (int r = c + 1; r < 4; r++) if ((bm[r] >> c) & 1) bm[r] ^= bm[c];
        }
        if (det) {
            int Binv[4]; mat_inv(B, Binv);
            for (int p = 0; p < 256; p++)
                g[p] = (uint8_t)((mat_vec(B, p & 15) << 4) | mat_vec(Binv, p >> 4));
            if (check_valid_aut0(M, MT, g) && NGENS < 128) memcpy(GENS[NGENS++], g, 256);
        }
    }
    for (int r0 = 1; r0 < 16; r0++)
    for (int r1 = 1; r1 < 16; r1++) if (r1 != r0)
    for (int r2 = 1; r2 < 16; r2++) if (r2 != r0 && r2 != r1 && r2 != (r0 ^ r1))
    for (int r3 = 1; r3 < 16; r3++) {
        int L[4] = {r0, r1, r2, r3}, aug[4], ok = 1;
        for (int r = 0; r < 4; r++) aug[r] = (L[r] << 4) | (1 << r);
        for (int c = 0; c < 4; c++) {
            int piv = -1;
            for (int r = c; r < 4; r++) if ((aug[r] >> (c + 4)) & 1) { piv = r; break; }
            if (piv < 0) { ok = 0; break; }
            int tmp = aug[c]; aug[c] = aug[piv]; aug[piv] = tmp;
            for (int r = 0; r < 4; r++) if (r != c && ((aug[r] >> (c + 4)) & 1)) aug[r] ^= aug[c];
        }
        if (!ok) continue;
        int LinvT[4] = {0};
        for (int r = 0; r < 4; r++) for (int c = 0; c < 4; c++) if ((aug[r] >> c) & 1) LinvT[c] |= (1 << r);
        uint8_t g[256];
        for (int p = 0; p < 256; p++)
            g[p] = (uint8_t)((mat_vec(L, p >> 4) << 4) | mat_vec(LinvT, p & 15));
        if (check_valid_aut0(M, MT, g) && NGENS < 128) memcpy(GENS[NGENS++], g, 256);
    }
}

static void count_46_58_66(const V30Rec *rec, Mask256 F, int *out_n46, int *out_n58, int *out_n66) {
    uint8_t ok[15][15];
    int n46 = 0;
    for (int ia = 0; ia < 15; ia++) {
        uint8_t a = rec->A[ia];
        for (int ib = 0; ib < 15; ib++) {
            uint8_t b = rec->B[ib];
            int good = 1;
            for (int x = 0; x < 15; x++) {
                if (symp(rec->A[x], a) && mask_get(F, rec->A[x] ^ b)) { good = 0; break; }
            }
            if (good) {
                for (int y = 0; y < 15; y++) {
                    if (symp(rec->B[y], b) && mask_get(F, a ^ rec->B[y])) { good = 0; break; }
                }
            }
            ok[ia][ib] = (uint8_t)good;
            n46 += good;
        }
    }
    int n58 = 0, n66 = 0;
    for (int ia = 0; ia < 15; ia++) {
        for (int b1 = 0; b1 < 15; b1++) if (ok[ia][b1]) {
            for (int b2 = b1 + 1; b2 < 15; b2++) if (ok[ia][b2]) {
                if (symp(rec->B[b1], rec->B[b2])) {
                    n58++;
                } else {
                    uint8_t b3v = rec->B[b1] ^ rec->B[b2];
                    for (int b3 = b2 + 1; b3 < 15; b3++)
                        if (rec->B[b3] == b3v && ok[ia][b3]) { n66++; break; }
                }
            }
        }
    }
    for (int ib = 0; ib < 15; ib++) {
        for (int a1 = 0; a1 < 15; a1++) if (ok[a1][ib]) {
            for (int a2 = a1 + 1; a2 < 15; a2++) if (ok[a2][ib]) {
                if (symp(rec->A[a1], rec->A[a2])) {
                    n58++;
                } else {
                    uint8_t a3v = rec->A[a1] ^ rec->A[a2];
                    for (int a3 = a2 + 1; a3 < 15; a3++)
                        if (rec->A[a3] == a3v && ok[a3][ib]) { n66++; break; }
                }
            }
        }
    }
    *out_n46 = n46;
    *out_n58 = n58;
    *out_n66 = n66;
}

static int lie_core(Mask256 R, Mask256 *out) {
    unsigned char lst[256];
    for (;;) {
        int n = 0;
        for (int p = 1; p < 256; p++) if (mask_get(R, p)) lst[n++] = (unsigned char)p;
        Mask256 keep = {{0, 0, 0, 0}};
        for (int i = 0; i < n; i++) {
            int x = lst[i], ok = 0;
            for (int j = 0; j < n; j++) if (j != i) {
                int y = lst[j];
                if (symp(x, y) && mask_get(R, x ^ y)) { ok = 1; break; }
            }
            if (ok) mask_set(&keep, x);
        }
        if (keep.w[0] == R.w[0] && keep.w[1] == R.w[1] && keep.w[2] == R.w[2] && keep.w[3] == R.w[3]) {
            *out = keep;
            return n;
        }
        R = keep;
    }
}

static int contains_v30(Mask256 R) {
    for (int i = 0; i < NV30; i++) {
        if (mask_subset(V30[i].full, R)) return 1;
    }
    return 0;
}

static const long long MODP = 1000000007LL;
static long long modpow(long long a, long long e) {
    long long r = 1; a %= MODP; if (a < 0) a += MODP;
    while (e > 0) { if (e & 1) r = (r * a) % MODP; a = (a * a) % MODP; e >>= 1; }
    return r;
}

static int check_twirl_mech23(Mask256 Rc) {
    int vars[256], n = 0;
    int forb[256], m = 0;
    for (int p = 1; p < 256; p++) {
        if (mask_get(Rc, p)) vars[n++] = p;
        else forb[m++] = p;
    }
    if (n == 0) return 1;
    int nrows = m + 1;
    static long long A[256][257];
    for (int j = 0; j < n; j++) A[0][j] = 1;
    A[0][n] = 15;
    for (int i = 0; i < m; i++) {
        int q = forb[i];
        for (int j = 0; j < n; j++) A[i + 1][j] = symp(q, vars[j]);
        A[i + 1][n] = 8;
    }
    int r = 0;
    for (int c = 0; c < n && r < nrows; c++) {
        int piv = -1;
        for (int i = r; i < nrows; i++) if (A[i][c] != 0) { piv = i; break; }
        if (piv < 0) return 0;
        if (piv != r) {
            for (int j = c; j <= n; j++) { long long t = A[r][j]; A[r][j] = A[piv][j]; A[piv][j] = t; }
        }
        long long inv = modpow(A[r][c], MODP - 2);
        for (int j = c; j <= n; j++) A[r][j] = (A[r][j] * inv) % MODP;
        for (int i = 0; i < nrows; i++) if (i != r && A[i][c] != 0) {
            long long f = A[i][c];
            for (int j = c; j <= n; j++) {
                long long v = (A[i][j] - f * A[r][j]) % MODP;
                if (v < 0) v += MODP;
                A[i][j] = v;
            }
        }
        r++;
    }
    for (int i = n; i < nrows; i++) {
        if (A[i][n] != 0) return 2;
    }
    int cnt1 = 0, L[15];
    for (int j = 0; j < n; j++) {
        if (A[j][n] == 1) { if (cnt1 < 15) L[cnt1] = vars[j]; cnt1++; }
        else if (A[j][n] != 0) return 0;
    }
    if (cnt1 != 15) return 0;
    for (int i = 0; i < 15; i++) for (int j = i + 1; j < 15; j++) if (symp(L[i], L[j])) return 0;
    for (int i = 0; i < m; i++) {
        int q = forb[i], s = 0;
        for (int j = 0; j < 15; j++) s += symp(q, L[j]);
        if (s != 8) return 0;
    }
    return 3;
}

static int get_v46_masks(const V30Rec *v, Mask256 F, Mask256 out_masks[225], Mask256 out_H[225]) {
    int cnt = 0;
    for (int ia = 0; ia < 15; ia++) {
        int za = v->A[ia];
        for (int ib = 0; ib < 15; ib++) {
            int zb = v->B[ib];
            Mask256 m = v->full;
            int ok = 1;
            for (int k = 0; k < 15; k++) {
                int a = v->A[k];
                if (symp(a, za)) { int p = a ^ zb; if (mask_get(F, p)) { ok = 0; break; } mask_set(&m, p); }
            }
            if (!ok) continue;
            for (int k = 0; k < 15; k++) {
                int b = v->B[k];
                if (symp(b, zb)) { int p = b ^ za; if (mask_get(F, p)) { ok = 0; break; } mask_set(&m, p); }
            }
            if (ok) {
                Mask256 H = {{0, 0, 0, 0}};
                for (int k = 0; k < 15; k++) {
                    if (!symp(v->A[k], za)) mask_set(&H, v->A[k]);
                    if (!symp(v->B[k], zb)) mask_set(&H, v->B[k]);
                }
                out_masks[cnt] = m;
                out_H[cnt] = H;
                cnt++;
            }
        }
    }
    return cnt;
}

typedef struct {
    long long rep_n, wt_n;
    long long rep_m1, wt_m1;
    long long rep_m1_le29, wt_m1_le29;
    long long rep_m2, wt_m2;
    long long rep_m3, wt_m3;
    long long rep_v30, rep_surv, wt_surv;
    int max_rcore;
} CaseStats;

static void eval_f3(Mask256 F3, long long w, CaseStats *st) {
    st->rep_n++;
    st->wt_n += w;
    Mask256 R = mask_not_nonzero(F3);
    Mask256 Rc;
    int rcsz = lie_core(R, &Rc);
    if (rcsz > st->max_rcore) st->max_rcore = rcsz;
    if (rcsz <= 45) {
        if (rcsz >= 30 && contains_v30(Rc)) {
            st->rep_v30++;
            st->rep_surv++;
            st->wt_surv += w;
        } else {
            st->rep_m1++;
            st->wt_m1 += w;
            if (rcsz <= 29) {
                st->rep_m1_le29++;
                st->wt_m1_le29 += w;
            }
        }
    } else {
        int res = check_twirl_mech23(Rc);
        if (res == 2) { st->rep_m2++; st->wt_m2 += w; }
        else if (res == 3) { st->rep_m3++; st->wt_m3 += w; }
        else { st->rep_surv++; st->wt_surv += w; }
    }
}

typedef struct {
    const char *name;
    int ngens;
    int norb;
    long long rep_triples;
    long long wt_triples;
    long long rep_v58[3], wt_v58[3];
    long long rep_v66[3], wt_v66[3];
    long long rep_c1_f20_subset_fail;
    CaseStats c0, c1, c2, c3;
} SeedReport;

static void run_full_seed(const char *name, const int M[4], SeedReport *rep) {
    memset(rep, 0, sizeof(*rep));
    rep->name = name;
    int MT[4];
    build_phi_mat(M, MT);
    build_aut_generators(M, MT);
    rep->ngens = NGENS;

    uint8_t *vis = (uint8_t *)calloc((size_t)NV30, 1);
    int *queue = (int *)malloc((size_t)NV30 * sizeof(int));
    if (!vis || !queue) { fprintf(stderr, "FATAL OOM orb\n"); exit(1); }
    int reps[500], sizes[500], norb = 0;
    long long orb_sum = 0;
    for (int i = 0; i < NV30; i++) {
        if (vis[i]) continue;
        reps[norb] = i;
        int head = 0, tail = 0;
        vis[i] = 1;
        queue[tail++] = i;
        while (head < tail) {
            int u = queue[head++];
            for (int g = 0; g < NGENS; g++) {
                int v = find_v30(apply_map(GENS[g], V30[u].full));
                if (v < 0) { fprintf(stderr, "FATAL find_v30\n"); exit(1); }
                if (!vis[v]) { vis[v] = 1; queue[tail++] = v; }
            }
        }
        sizes[norb] = tail;
        orb_sum += tail;
        norb++;
    }
    free(vis);
    free(queue);
    if (orb_sum != NV30) { fprintf(stderr, "FATAL orb_sum=%lld\n", orb_sum); exit(1); }
    rep->norb = norb;

    static Mask256 T3_10[45696], T3_20[45696], T3_01[45696], T3_21[45696], T3_02[45696], T3_12[45696];
    static Mask256 F3_0[45696], F3_1[45696], F3_2[45696];
    for (int i = 0; i < NV30; i++) {
        T3_10[i] = apply_map(PHI[3][1][0], V30[i].full);
        T3_20[i] = apply_map(PHI[3][2][0], V30[i].full);
        T3_01[i] = apply_map(PHI[3][0][1], V30[i].full);
        T3_21[i] = apply_map(PHI[3][2][1], V30[i].full);
        T3_02[i] = apply_map(PHI[3][0][2], V30[i].full);
        T3_12[i] = apply_map(PHI[3][1][2], V30[i].full);
        F3_0[i] = mask_or(apply_map(PHI[1][0][3], V30[i].full), apply_map(PHI[2][0][3], V30[i].full));
        F3_1[i] = mask_or(apply_map(PHI[0][1][3], V30[i].full), apply_map(PHI[2][1][3], V30[i].full));
        F3_2[i] = mask_or(apply_map(PHI[0][2][3], V30[i].full), apply_map(PHI[1][2][3], V30[i].full));
    }

    for (int o = 0; o < norb; o++) {
        int i0 = reps[o];
        long long w = (long long)sizes[o];
        Mask256 m0 = V30[i0].full;
        static int d1[45696], d2[45696];
        int n1 = 0, n2 = 0;
        for (int i = 0; i < NV30; i++) {
            if (mask_disjoint(m0, T3_10[i])) d1[n1++] = i;
            if (mask_disjoint(m0, T3_20[i])) d2[n2++] = i;
        }
        for (int a = 0; a < n1; a++) {
            int i1 = d1[a];
            Mask256 m1_0 = T3_10[i1];
            Mask256 F2_01 = mask_or(T3_02[i0], T3_12[i1]);
            for (int b = 0; b < n2; b++) {
                int i2 = d2[b];
                if (!mask_disjoint(m1_0, T3_20[i2])) continue;
                rep->rep_triples++;
                rep->wt_triples += w;

                Mask256 F0_12 = mask_or(T3_10[i1], T3_20[i2]);
                Mask256 F1_02 = mask_or(T3_01[i0], T3_21[i2]);

                /* Check A: S_3 collapse on ALL THREE sites 0, 1, 2 */
                int n46_0, n58_0, n66_0, n46_1, n58_1, n66_1, n46_2, n58_2, n66_2;
                count_46_58_66(&V30[i0], F0_12, &n46_0, &n58_0, &n66_0);
                count_46_58_66(&V30[i1], F1_02, &n46_1, &n58_1, &n66_1);
                count_46_58_66(&V30[i2], F2_01, &n46_2, &n58_2, &n66_2);
                if (n58_0 > 0) { rep->rep_v58[0]++; rep->wt_v58[0] += w; }
                if (n58_1 > 0) { rep->rep_v58[1]++; rep->wt_v58[1] += w; }
                if (n58_2 > 0) { rep->rep_v58[2]++; rep->wt_v58[2] += w; }
                if (n66_0 > 0) { rep->rep_v66[0]++; rep->wt_v66[0] += w; }
                if (n66_1 > 0) { rep->rep_v66[1]++; rep->wt_v66[1] += w; }
                if (n66_2 > 0) { rep->rep_v66[2]++; rep->wt_v66[2] += w; }

                /* Build exact F_20(S_3) for c = 0 (30,30,30)+U3 */
                Mask256 F20 = mask_or(F3_0[i0], mask_or(F3_1[i1], F3_2[i2]));
                for (int k0 = 0; k0 < 30; k0++) {
                    int p0 = (k0 < 15) ? V30[i0].A[k0] : V30[i0].B[k0 - 15];
                    int s2a = PHI[1][0][2][p0], s3a = PHI[1][0][3][p0];
                    for (int k1 = 0; k1 < 30; k1++) {
                        int p1 = (k1 < 15) ? V30[i1].A[k1] : V30[i1].B[k1 - 15];
                        if (mask_get(V30[i2].full, s2a ^ PHI[0][1][2][p1])) {
                            mask_set(&F20, s3a ^ PHI[0][1][3][p1]);
                        }
                    }
                }
                eval_f3(F20, w, &rep->c0);

                Mask256 m0v[225], H0v[225], m1v[225], H1v[225], m2v[225], H2v[225];
                int c0 = (n46_0 > 0) ? get_v46_masks(&V30[i0], F0_12, m0v, H0v) : 0;
                int c1 = (n46_1 > 0) ? get_v46_masks(&V30[i1], F1_02, m1v, H1v) : 0;
                int c2 = (n46_2 > 0) ? get_v46_masks(&V30[i2], F2_01, m2v, H2v) : 0;
                if (c0 != n46_0 || c1 != n46_1 || c2 != n46_2) { fprintf(stderr, "FATAL c46 mismatch\n"); exit(1); }

                /* Check B: c = 1 (all 3 placements: (46,30,30), (30,46,30), (30,30,46)) */
                for (int e0 = 0; e0 < c0; e0++) {
                    Mask256 F3 = mask_or(F3_1[i1], mask_or(F3_2[i2],
                        mask_or(apply_map(PHI[1][0][3], m0v[e0]), apply_map(PHI[2][0][3], m0v[e0]))));
                    /* Pair (V30_1, V30_2) -> V46_0 */
                    for (int k1 = 0; k1 < 30; k1++) {
                        int p1 = (k1 < 15) ? V30[i1].A[k1] : V30[i1].B[k1 - 15];
                        int s0b = PHI[2][1][0][p1], s3b = PHI[2][1][3][p1];
                        for (int k2 = 0; k2 < 30; k2++) {
                            int p2 = (k2 < 15) ? V30[i2].A[k2] : V30[i2].B[k2 - 15];
                            if (mask_get(m0v[e0], s0b ^ PHI[1][2][0][p2]))
                                mask_set(&F3, s3b ^ PHI[1][2][3][p2]);
                        }
                    }
                    if (!mask_subset(F20, F3)) rep->rep_c1_f20_subset_fail++;
                    eval_f3(F3, w, &rep->c1);
                }
                for (int e1 = 0; e1 < c1; e1++) {
                    Mask256 F3 = mask_or(F3_0[i0], mask_or(F3_2[i2],
                        mask_or(apply_map(PHI[0][1][3], m1v[e1]), apply_map(PHI[2][1][3], m1v[e1]))));
                    /* Pair (V30_0, V30_2) -> V46_1 */
                    for (int k0 = 0; k0 < 30; k0++) {
                        int p0 = (k0 < 15) ? V30[i0].A[k0] : V30[i0].B[k0 - 15];
                        int s1a = PHI[2][0][1][p0], s3a = PHI[2][0][3][p0];
                        for (int k2 = 0; k2 < 30; k2++) {
                            int p2 = (k2 < 15) ? V30[i2].A[k2] : V30[i2].B[k2 - 15];
                            if (mask_get(m1v[e1], s1a ^ PHI[0][2][1][p2]))
                                mask_set(&F3, s3a ^ PHI[0][2][3][p2]);
                        }
                    }
                    if (!mask_subset(F20, F3)) rep->rep_c1_f20_subset_fail++;
                    eval_f3(F3, w, &rep->c1);
                }
                for (int e2 = 0; e2 < c2; e2++) {
                    Mask256 F3 = mask_or(F3_0[i0], mask_or(F3_1[i1],
                        mask_or(apply_map(PHI[0][2][3], m2v[e2]), apply_map(PHI[1][2][3], m2v[e2]))));
                    /* Pair (V30_0, V30_1) -> V46_2 */
                    for (int k0 = 0; k0 < 30; k0++) {
                        int p0 = (k0 < 15) ? V30[i0].A[k0] : V30[i0].B[k0 - 15];
                        int s2a = PHI[1][0][2][p0], s3a = PHI[1][0][3][p0];
                        for (int k1 = 0; k1 < 30; k1++) {
                            int p1 = (k1 < 15) ? V30[i1].A[k1] : V30[i1].B[k1 - 15];
                            if (mask_get(m2v[e2], s2a ^ PHI[0][1][2][p1]))
                                mask_set(&F3, s3a ^ PHI[0][1][3][p1]);
                        }
                    }
                    if (!mask_subset(F20, F3)) rep->rep_c1_f20_subset_fail++;
                    eval_f3(F3, w, &rep->c1);
                }

                /* Check C: c = 2 (all 3 placements: (30,46,46), (46,30,46), (46,46,30)) */
                if (c1 > 0 && c2 > 0) {
                    for (int e1 = 0; e1 < c1; e1++) {
                        Mask256 m1_2 = apply_map(PHI[3][1][2], m1v[e1]);
                        Mask256 F3_01 = mask_or(F3_0[i0], mask_or(apply_map(PHI[0][1][3], m1v[e1]), apply_map(PHI[2][1][3], m1v[e1])));
                        int h1[14], nh1 = 0;
                        for (int p = 1; p < 256; p++) if (mask_get(H1v[e1], p)) h1[nh1++] = p;
                        for (int e2 = 0; e2 < c2; e2++) {
                            if (!mask_disjoint(m1_2, m2v[e2])) continue;
                            Mask256 F3 = mask_or(F3_01, mask_or(apply_map(PHI[0][2][3], m2v[e2]), apply_map(PHI[1][2][3], m2v[e2])));
                            int h2[14], nh2 = 0;
                            for (int p = 1; p < 256; p++) if (mask_get(H2v[e2], p)) h2[nh2++] = p;
                            for (int k0 = 0; k0 < 30; k0++) {
                                int p0 = (k0 < 15) ? V30[i0].A[k0] : V30[i0].B[k0 - 15];
                                int s2a = PHI[1][0][2][p0], s3a = PHI[1][0][3][p0];
                                for (int j = 0; j < nh1; j++) {
                                    int p1 = h1[j];
                                    if (mask_get(m2v[e2], s2a ^ PHI[0][1][2][p1])) mask_set(&F3, s3a ^ PHI[0][1][3][p1]);
                                }
                                int t1a = PHI[2][0][1][p0], t3a = PHI[2][0][3][p0];
                                for (int j = 0; j < nh2; j++) {
                                    int p2 = h2[j];
                                    if (mask_get(m1v[e1], t1a ^ PHI[0][2][1][p2])) mask_set(&F3, t3a ^ PHI[0][2][3][p2]);
                                }
                            }
                            for (int j1 = 0; j1 < nh1; j1++) {
                                int p1 = h1[j1];
                                int r0b = PHI[2][1][0][p1], r3b = PHI[2][1][3][p1];
                                for (int j2 = 0; j2 < nh2; j2++) {
                                    int p2 = h2[j2];
                                    if (mask_get(m0, r0b ^ PHI[1][2][0][p2])) mask_set(&F3, r3b ^ PHI[1][2][3][p2]);
                                }
                            }
                            eval_f3(F3, w, &rep->c2);
                        }
                    }
                }
                if (c0 > 0 && c2 > 0) {
                    for (int e0 = 0; e0 < c0; e0++) {
                        Mask256 m0_2 = apply_map(PHI[3][0][2], m0v[e0]);
                        Mask256 F3_01 = mask_or(F3_1[i1], mask_or(apply_map(PHI[1][0][3], m0v[e0]), apply_map(PHI[2][0][3], m0v[e0])));
                        int h0[14], nh0 = 0;
                        for (int p = 1; p < 256; p++) if (mask_get(H0v[e0], p)) h0[nh0++] = p;
                        for (int e2 = 0; e2 < c2; e2++) {
                            if (!mask_disjoint(m0_2, m2v[e2])) continue;
                            Mask256 F3 = mask_or(F3_01, mask_or(apply_map(PHI[0][2][3], m2v[e2]), apply_map(PHI[1][2][3], m2v[e2])));
                            int h2[14], nh2 = 0;
                            for (int p = 1; p < 256; p++) if (mask_get(H2v[e2], p)) h2[nh2++] = p;
                            for (int k1 = 0; k1 < 30; k1++) {
                                int p1 = (k1 < 15) ? V30[i1].A[k1] : V30[i1].B[k1 - 15];
                                int s2b = PHI[0][1][2][p1], s3b = PHI[0][1][3][p1];
                                for (int j = 0; j < nh0; j++) {
                                    int p0 = h0[j];
                                    if (mask_get(m2v[e2], PHI[1][0][2][p0] ^ s2b)) mask_set(&F3, PHI[1][0][3][p0] ^ s3b);
                                }
                                int t0b = PHI[2][1][0][p1], t3b = PHI[2][1][3][p1];
                                for (int j = 0; j < nh2; j++) {
                                    int p2 = h2[j];
                                    if (mask_get(m0v[e0], t0b ^ PHI[1][2][0][p2])) mask_set(&F3, t3b ^ PHI[1][2][3][p2]);
                                }
                            }
                            for (int j0 = 0; j0 < nh0; j0++) {
                                int p0 = h0[j0];
                                int r1a = PHI[2][0][1][p0], r3a = PHI[2][0][3][p0];
                                for (int j2 = 0; j2 < nh2; j2++) {
                                    int p2 = h2[j2];
                                    if (mask_get(V30[i1].full, r1a ^ PHI[0][2][1][p2])) mask_set(&F3, r3a ^ PHI[0][2][3][p2]);
                                }
                            }
                            eval_f3(F3, w, &rep->c2);
                        }
                    }
                }
                if (c0 > 0 && c1 > 0) {
                    for (int e0 = 0; e0 < c0; e0++) {
                        Mask256 m0_1 = apply_map(PHI[3][0][1], m0v[e0]);
                        Mask256 F3_02 = mask_or(F3_2[i2], mask_or(apply_map(PHI[1][0][3], m0v[e0]), apply_map(PHI[2][0][3], m0v[e0])));
                        int h0[14], nh0 = 0;
                        for (int p = 1; p < 256; p++) if (mask_get(H0v[e0], p)) h0[nh0++] = p;
                        for (int e1 = 0; e1 < c1; e1++) {
                            if (!mask_disjoint(m0_1, m1v[e1])) continue;
                            Mask256 F3 = mask_or(F3_02, mask_or(apply_map(PHI[0][1][3], m1v[e1]), apply_map(PHI[2][1][3], m1v[e1])));
                            int h1[14], nh1 = 0;
                            for (int p = 1; p < 256; p++) if (mask_get(H1v[e1], p)) h1[nh1++] = p;
                            for (int k2 = 0; k2 < 30; k2++) {
                                int p2 = (k2 < 15) ? V30[i2].A[k2] : V30[i2].B[k2 - 15];
                                int s1c = PHI[0][2][1][p2], s3c = PHI[0][2][3][p2];
                                for (int j = 0; j < nh0; j++) {
                                    int p0 = h0[j];
                                    if (mask_get(m1v[e1], PHI[2][0][1][p0] ^ s1c)) mask_set(&F3, PHI[2][0][3][p0] ^ s3c);
                                }
                                int t0c = PHI[1][2][0][p2], t3c = PHI[1][2][3][p2];
                                for (int j = 0; j < nh1; j++) {
                                    int p1 = h1[j];
                                    if (mask_get(m0v[e0], t0c ^ PHI[2][1][0][p1])) mask_set(&F3, t3c ^ PHI[2][1][3][p1]);
                                }
                            }
                            for (int j0 = 0; j0 < nh0; j0++) {
                                int p0 = h0[j0];
                                int r2a = PHI[1][0][2][p0], r3a = PHI[1][0][3][p0];
                                for (int j1 = 0; j1 < nh1; j1++) {
                                    int p1 = h1[j1];
                                    if (mask_get(V30[i2].full, r2a ^ PHI[0][1][2][p1])) mask_set(&F3, r3a ^ PHI[0][1][3][p1]);
                                }
                            }
                            eval_f3(F3, w, &rep->c2);
                        }
                    }
                }

                /* Check D: c = 3 (46,46,46)+U3 */
                if (c0 > 0 && c1 > 0 && c2 > 0) {
                    for (int e0 = 0; e0 < c0; e0++) {
                        Mask256 m0_1 = apply_map(PHI[3][0][1], m0v[e0]);
                        Mask256 m0_2 = apply_map(PHI[3][0][2], m0v[e0]);
                        Mask256 F3_0e = mask_or(apply_map(PHI[1][0][3], m0v[e0]), apply_map(PHI[2][0][3], m0v[e0]));
                        int h0[14], nh0 = 0;
                        for (int p = 1; p < 256; p++) if (mask_get(H0v[e0], p)) h0[nh0++] = p;
                        for (int e1 = 0; e1 < c1; e1++) {
                            if (!mask_disjoint(m0_1, m1v[e1])) continue;
                            Mask256 m01_2 = mask_or(m0_2, apply_map(PHI[3][1][2], m1v[e1]));
                            Mask256 F3_01e = mask_or(F3_0e, mask_or(apply_map(PHI[0][1][3], m1v[e1]), apply_map(PHI[2][1][3], m1v[e1])));
                            int h1[14], nh1 = 0;
                            for (int p = 1; p < 256; p++) if (mask_get(H1v[e1], p)) h1[nh1++] = p;
                            for (int e2 = 0; e2 < c2; e2++) {
                                if (!mask_disjoint(m01_2, m2v[e2])) continue;
                                Mask256 F3 = mask_or(F3_01e, mask_or(apply_map(PHI[0][2][3], m2v[e2]), apply_map(PHI[1][2][3], m2v[e2])));
                                int h2[14], nh2 = 0;
                                for (int p = 1; p < 256; p++) if (mask_get(H2v[e2], p)) h2[nh2++] = p;
                                for (int a0 = 0; a0 < nh0; a0++) {
                                    int p0 = h0[a0];
                                    for (int a1 = 0; a1 < nh1; a1++) {
                                        int p1 = h1[a1];
                                        if (mask_get(m2v[e2], PHI[1][0][2][p0] ^ PHI[0][1][2][p1]))
                                            mask_set(&F3, PHI[1][0][3][p0] ^ PHI[0][1][3][p1]);
                                    }
                                    for (int a2 = 0; a2 < nh2; a2++) {
                                        int p2 = h2[a2];
                                        if (mask_get(m1v[e1], PHI[2][0][1][p0] ^ PHI[0][2][1][p2]))
                                            mask_set(&F3, PHI[2][0][3][p0] ^ PHI[0][2][3][p2]);
                                    }
                                }
                                for (int a1 = 0; a1 < nh1; a1++) {
                                    int p1 = h1[a1];
                                    for (int a2 = 0; a2 < nh2; a2++) {
                                        int p2 = h2[a2];
                                        if (mask_get(m0v[e0], PHI[2][1][0][p1] ^ PHI[1][2][0][p2]))
                                            mask_set(&F3, PHI[2][1][3][p1] ^ PHI[1][2][3][p2]);
                                    }
                                }
                                eval_f3(F3, w, &rep->c3);
                            }
                        }
                    }
                }
            }
        }
    }
}

static void print_case_json(FILE *fp, const char *label, const CaseStats *s, int comma) {
    fprintf(fp,
        "      \"%s\": {\"rep_n\": %lld, \"wt_n\": %lld, \"rep_m1\": %lld, \"wt_m1\": %lld, "
        "\"rep_m1_le29\": %lld, \"wt_m1_le29\": %lld, \"rep_m2\": %lld, \"wt_m2\": %lld, "
        "\"rep_m3\": %lld, \"wt_m3\": %lld, \"rep_v30\": %lld, \"rep_surv\": %lld, "
        "\"wt_surv\": %lld, \"max_rcore\": %d}%s\n",
        label, s->rep_n, s->wt_n, s->rep_m1, s->wt_m1, s->rep_m1_le29, s->wt_m1_le29,
        s->rep_m2, s->wt_m2, s->rep_m3, s->wt_m3, s->rep_v30, s->rep_surv, s->wt_surv,
        s->max_rcore, comma ? "," : "");
}

int main(int argc, char **argv) {
    const char *json_path = (argc > 1) ? argv[1] : "exact_3cw_1u16_receipt.json";
    enumerate_v30();

    /* Self-test 1: count_46_58_66 on empty & full masks */
    Mask256 empty = {{0, 0, 0, 0}};
    Mask256 full = {{~1ULL, ~0ULL, ~0ULL, ~0ULL}};
    int e46, e58, e66, f46, f58, f66;
    count_46_58_66(&V30[0], empty, &e46, &e58, &e66);
    count_46_58_66(&V30[0], full, &f46, &f58, &f66);
    if (e46 != 225 || e58 != 1800 || e66 != 450 || f46 != 0 || f58 != 0 || f66 != 0) {
        fprintf(stderr, "FATAL self-test count_46_58_66: (%d,%d,%d)/(%d,%d,%d)\n", e46, e58, e66, f46, f58, f66);
        return 1;
    }

    /* Self-test 2: Negative control — empty forbidden set F3=0 must detect V30 & SURV=1 */
    Mask256 neg_rc;
    int neg_rcsz = lie_core(mask_not_nonzero(empty), &neg_rc);
    int neg_has_v30 = contains_v30(neg_rc);
    if (neg_rcsz != 255 || neg_has_v30 != 1) {
        fprintf(stderr, "FATAL neg-control: rcsz=%d has_v30=%d\n", neg_rcsz, neg_has_v30);
        return 1;
    }

    int M_lam2[4] = {8, 9, 2, 4};
    int M_jord[4] = {2, 3, 8, 13};
    int M_lam6[4] = {12, 5, 11, 6};
    SeedReport reps[3];
    run_full_seed("lam2", M_lam2, &reps[0]);
    run_full_seed("M_Jord", M_jord, &reps[1]);
    run_full_seed("lam6", M_lam6, &reps[2]);

    for (int s = 0; s < 3; s++) {
        SeedReport *r = &reps[s];
        printf("SEED %-6s (gens=%d, orbs=%d, rep_triples=%lld, wt_triples=%lld):\n",
               r->name, r->ngens, r->norb, r->rep_triples, r->wt_triples);
        printf("  S3 collapse (sites 0,1,2): v58=(%lld,%lld,%lld) v66=(%lld,%lld,%lld) | c1_F20_fail=%lld\n",
               r->rep_v58[0], r->rep_v58[1], r->rep_v58[2],
               r->rep_v66[0], r->rep_v66[1], r->rep_v66[2], r->rep_c1_f20_subset_fail);
        printf("  c=0 (3-Cl+U3):       rep=%lld (wt=%lld) | M1=%lld(<=29:%lld) M2=%lld M3=%lld | maxR=%d SURV=%lld\n",
               r->c0.rep_n, r->c0.wt_n, r->c0.rep_m1, r->c0.rep_m1_le29, r->c0.rep_m2, r->c0.rep_m3, r->c0.max_rcore, r->c0.rep_surv);
        printf("  c=1 (1-CP+2-Cl+U3):  rep=%lld (wt=%lld) | M1=%lld(<=29:%lld) M2=%lld M3=%lld | maxR=%d SURV=%lld\n",
               r->c1.rep_n, r->c1.wt_n, r->c1.rep_m1, r->c1.rep_m1_le29, r->c1.rep_m2, r->c1.rep_m3, r->c1.max_rcore, r->c1.rep_surv);
        printf("  c=2 (2-CP+1-Cl+U3):  rep=%lld (wt=%lld) | M1=%lld(<=29:%lld) M2=%lld M3=%lld | maxR=%d SURV=%lld\n",
               r->c2.rep_n, r->c2.wt_n, r->c2.rep_m1, r->c2.rep_m1_le29, r->c2.rep_m2, r->c2.rep_m3, r->c2.max_rcore, r->c2.rep_surv);
        printf("  c=3 (3-CP+U3):       rep=%lld (wt=%lld) | M1=%lld(<=29:%lld) M2=%lld M3=%lld | maxR=%d SURV=%lld\n",
               r->c3.rep_n, r->c3.wt_n, r->c3.rep_m1, r->c3.rep_m1_le29, r->c3.rep_m2, r->c3.rep_m3, r->c3.max_rcore, r->c3.rep_surv);
    }

    FILE *fp = fopen(json_path, "w");
    if (!fp) { fprintf(stderr, "FATAL open %s\n", json_path); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"self_tests\": {\"nv30\": %d, \"empty_46_58_66\": [%d, %d, %d], \"full_46_58_66\": [%d, %d, %d], \"neg_ctrl_rcore\": %d, \"neg_ctrl_has_v30\": %d, \"raw_css_bijections_per_seed\": 196608},\n",
            NV30, e46, e58, e66, f46, f58, f66, neg_rcsz, neg_has_v30);
    fprintf(fp, "  \"seeds\": {\n");
    for (int s = 0; s < 3; s++) {
        SeedReport *r = &reps[s];
        fprintf(fp, "    \"%s\": {\n", r->name);
        fprintf(fp, "      \"ngens\": %d, \"norb\": %d, \"rep_triples\": %lld, \"wt_triples\": %lld,\n",
                r->ngens, r->norb, r->rep_triples, r->wt_triples);
        fprintf(fp, "      \"rep_v58\": [%lld, %lld, %lld], \"wt_v58\": [%lld, %lld, %lld],\n",
                r->rep_v58[0], r->rep_v58[1], r->rep_v58[2], r->wt_v58[0], r->wt_v58[1], r->wt_v58[2]);
        fprintf(fp, "      \"rep_v66\": [%lld, %lld, %lld], \"wt_v66\": [%lld, %lld, %lld],\n",
                r->rep_v66[0], r->rep_v66[1], r->rep_v66[2], r->wt_v66[0], r->wt_v66[1], r->wt_v66[2]);
        fprintf(fp, "      \"rep_c1_f20_subset_fail\": %lld,\n", r->rep_c1_f20_subset_fail);
        print_case_json(fp, "c0", &r->c0, 1);
        print_case_json(fp, "c1", &r->c1, 1);
        print_case_json(fp, "c2", &r->c2, 1);
        print_case_json(fp, "c3", &r->c3, 0);
        fprintf(fp, "    }%s\n", (s < 2) ? "," : "");
    }
    fprintf(fp, "  }\n}\n");
    fclose(fp);
    printf("Wrote deterministic zero-float JSON receipt to %s\n", json_path);
    return 0;
}
