#!/usr/bin/env python3
"""
Turn 46 — Exhaustive F_16 Hermitian Classification & Complete Screening of ALL
C_5 m=2 (5-cycle on 0..4 + 2 local c_5 on {5,6}, id on {7}) s=11 Binary Stabilizer Codes.

Pure Python stdlib (zero floats, zero numpy/scipy).
Outputs: c5_m2_s11_classification_and_escapes.json.gz
"""
import gzip
import json
import time
from itertools import combinations

t0 = time.time()

def popcount(x):
    return bin(x).count("1")

def omega4(a, b):
    return (((a >> 0) & (b >> 1)) ^ ((a >> 1) & (b >> 0)) ^
            ((a >> 2) & (b >> 3)) ^ ((a >> 3) & (b >> 2))) & 1

def symp_swap32(v):
    return ((v & 0x55555555) << 1) | ((v & 0xaaaaaaaa) >> 1)

def omega32(a, b):
    return popcount(a & symp_swap32(b)) & 1

def wt8(v):
    w = 0
    for t in range(8):
        if (v >> (4 * t)) & 0xF:
            w += 1
    return w

def rref_basis(vecs):
    pivs = []
    for v in vecs:
        for pb, pv in pivs:
            if (v >> pb) & 1:
                v ^= pv
        if v:
            pb = v.bit_length() - 1
            pivs = [(b, (p ^ v) if ((p >> pb) & 1) else p) for b, p in pivs]
            pivs.append((pb, v))
            pivs.sort(reverse=True)
    return pivs

def nullspace_basis(rows, nbits=32):
    pivs = rref_basis(rows)
    piv_bits = {pb for pb, _ in pivs}
    free_bits = [b for b in range(nbits) if b not in piv_bits]
    ns = []
    for fb in free_bits:
        x = 1 << fb
        for pb, pv in pivs:
            if (pv >> fb) & 1:
                x |= 1 << pb
        ns.append(x)
    return ns

# --- F_16 = e4 * F_2[x]/(x^5 - 1) exact tables ---
def poly_mul5(a, b):
    res = 0
    for i in range(5):
        if (a >> i) & 1:
            for j in range(5):
                if (b >> j) & 1:
                    res ^= 1 << ((i + j) % 5)
    return res

def poly_recip5(p):
    r = 0
    for i in range(5):
        if (p >> i) & 1:
            r ^= 1 << ((5 - i) % 5)
    return r

e4 = 0b11110
assert poly_mul5(e4, e4) == e4
V4_el = [0] * 16
for c in range(16):
    v = 0
    for k in range(4):
        if (c >> k) & 1:
            v ^= poly_mul5(1 << k, e4)
    V4_el[c] = v
f16_from_poly = {v: i for i, v in enumerate(V4_el)}
mul16 = [[f16_from_poly[poly_mul5(V4_el[i], V4_el[j])] for j in range(16)] for i in range(16)]
one16 = f16_from_poly[e4]
inv16 = [0] * 16
for a in range(1, 16):
    for b in range(1, 16):
        if mul16[a][b] == one16:
            inv16[a] = b
conj16 = [f16_from_poly[poly_recip5(V4_el[a])] for a in range(16)]
norm16 = [mul16[a][conj16[a]] for a in range(16)]
e4_pow = [f16_from_poly[poly_mul5(1 << k, e4)] for k in range(4)]

# Local c_5 in Sp(4,2) rescaled to unit Hermitian multiplier lam = 1
c5 = (2, 5, 10, 14)
def apply_sp4_vec(g, v):
    out = 0
    for i in range(4):
        if (v >> i) & 1:
            out ^= g[i]
    return out

c5_pows = [1]
for _ in range(4):
    c5_pows.append(apply_sp4_vec(c5, c5_pows[-1]))
assert apply_sp4_vec(c5, c5_pows[4]) == 1
phi_raw = [0] * 16
for a in range(16):
    v = 0
    for k in range(4):
        if (a >> k) & 1:
            v ^= c5_pows[k]
    phi_raw[a] = v
s_scale = next(x for x in range(1, 16) if mul16[norm16[x]][13] == one16)
phi = [phi_raw[mul16[s_scale][a]] for a in range(16)]
for a in range(16):
    for b in range(16):
        assert omega4(phi[a], phi[b]) == (V4_el[mul16[a][conj16[b]]] & 1)

def vec6_to_int(u, a5, a6):
    res = (phi[a5] << 20) | (phi[a6] << 24)
    for j in range(4):
        m = V4_el[u[j]]
        for t in range(5):
            if (m >> t) & 1:
                res |= 1 << (4 * t + j)
    return res

def v1_5_to_int(c, d):
    res = d << 28
    for t in range(5):
        res |= c << (4 * t)
    return res

def herm4_pair(u, v):
    return (mul16[u[0]][conj16[v[1]]] ^ mul16[u[1]][conj16[v[0]]] ^
            mul16[u[2]][conj16[v[3]]] ^ mul16[u[3]][conj16[v[2]]])

def herm4(u):
    return herm4_pair(u, u)

def wt04(t):
    return popcount(V4_el[t[0]] | V4_el[t[1]] | V4_el[t[2]] | V4_el[t[3]])

def min_wt04(t):
    if t == (0, 0, 0, 0):
        return 0
    return min(wt04((mul16[c][t[0]], mul16[c][t[1]], mul16[c][t[2]], mul16[c][t[3]])) for c in range(1, 16))

def norm_f16_4(t):
    for x in t:
        if x:
            ix = inv16[x]
            return tuple(mul16[ix][y] for y in t)
    return t

# Enumerate Sp(4,2)
sp4 = []
for e0 in range(1, 16):
    for e1 in range(1, 16):
        if omega4(e0, e1) != 1: continue
        for e2 in range(1, 16):
            if omega4(e0, e2) or omega4(e1, e2): continue
            for e3_ in range(1, 16):
                if omega4(e0, e3_) or omega4(e1, e3_) or omega4(e2, e3_) != 1: continue
                sp4.append((e0, e1, e2, e3_))
assert len(sp4) == 720

def apply_sp4_f16(g, tup):
    out = [0, 0, 0, 0]
    for i in range(4):
        ti = tup[i]
        if ti:
            gi = g[i]
            for j in range(4):
                if (gi >> j) & 1:
                    out[j] ^= ti
    return tuple(out)

# PG(3, 16) orbits under Sp(4,2)
lines4 = [t for a in range(16) for b in range(16) for c in range(16) for d in range(16)
          for t in [(a, b, c, d)] if t != (0, 0, 0, 0) and norm_f16_4(t) == t]
assert len(lines4) == 4369
seen = set(); orbs4 = []
for t in lines4:
    if t in seen: continue
    orb = {norm_f16_4(apply_sp4_f16(g, t)) for g in sp4}
    seen |= orb
    orbs4.append((t, len(orb), min_wt04(t), herm4(t)))
assert len(orbs4) == 18 and sum(x[1] for x in orbs4) == 4369

norm_reps = {}
for x in range(1, 16):
    if norm16[x] not in norm_reps:
        norm_reps[norm16[x]] = x

# Build H1_dim3 reps up to Sp(4,2)_7 (30 reps)
H1_dim3 = []
for r in range(1, 16):
    perp_r = [x for x in range(1, 16) if omega4(x, r) == 0 and x != r]
    a = perp_r[0]; b = next(x for x in perp_r if omega4(a, x) == 1)
    H1_dim3.append([v1_5_to_int(r, 0), v1_5_to_int(a, 1), v1_5_to_int(b, 2)])
    H1_dim3.append([v1_5_to_int(r, 4), v1_5_to_int(a, 1), v1_5_to_int(b, 2)])
assert len(H1_dim3) == 30

# --- Build Case A2 (130 H_4 orbits) and verify Case A1 (6-site, m=1) == 0 ---
H4_A2 = []
valid_A1_total = 0
for u, sz, mw, h in orbs4:
    if mw != 5 or h != 0: continue
    stab_u = [g for g in sp4 if norm_f16_4(apply_sp4_f16(g, u)) == u]
    u_perp = [x for a in range(16) for b in range(16) for c in range(16) for d in range(16)
              for x in [(a, b, c, d)] if herm4_pair(u, x) == 0]
    u_span = {tuple(mul16[c][x] for x in u) for c in range(16)}
    coset_reps = []; seen_w = set()
    for w in u_perp:
        if w in seen_w: continue
        coset_reps.append(w)
        for cu in u_span: seen_w.add(tuple(w[j] ^ cu[j] for j in range(4)))
    valid_w = []
    for w in coset_reps:
        hw = herm4(w)
        mw_cos = 5
        for cu in u_span:
            z = (w[0] ^ cu[0], w[1] ^ cu[1], w[2] ^ cu[2], w[3] ^ cu[3])
            w_z = min_wt04(z)
            if w_z < mw_cos: mw_cos = w_z
            if mw_cos < 3: break
        if hw == one16 and mw_cos >= 4:
            valid_A1_total += 1
        nb = one16 ^ hw
        if nb != 0 and mw_cos >= 3:
            valid_w.append((w, norm_reps[nb]))
    cseen = set()
    for w, b6 in valid_w:
        coset = frozenset(tuple(w[j] ^ cu[j] for j in range(4)) for cu in u_span)
        if coset in cseen: continue
        orb_c = set()
        for g in stab_u:
            gw = apply_sp4_f16(g, w)
            orb_c.add(frozenset(tuple(gw[j] ^ cu[j] for j in range(4)) for cu in u_span))
        cseen |= orb_c
        gens8 = [vec6_to_int(tuple(mul16[p][u[j]] for j in range(4)), 0, 0) for p in e4_pow] + \
                [vec6_to_int(tuple(mul16[p][w[j]] for j in range(4)), p, mul16[p][b6]) for p in e4_pow]
        H4_A2.append(("A2", len(H4_A2), sz * len(orb_c), gens8))
assert valid_A1_total == 0 and len(H4_A2) == 130

# --- Build Case B (776 H_4 orbits) ---
H4_B = []
for t, sz, mw, h in orbs4:
    if mw < 4 or h == 0: continue
    s = next(x for x in range(1, 16) if mul16[norm16[x]][h] == one16)
    u = tuple(mul16[s][x] for x in t)
    stab_u = [g for g in sp4 if norm_f16_4(apply_sp4_f16(g, u)) == t]
    good_w = []
    for tw in lines4:
        if herm4_pair(u, tw) != 0: continue
        htw = herm4(tw)
        if htw == 0 or min_wt04(tw) < 4: continue
        sw = next(x for x in range(1, 16) if mul16[norm16[x]][htw] == one16)
        w = tuple(mul16[sw][x] for x in tw)
        if all(min_wt04((u[0] ^ mul16[c][w[0]], u[1] ^ mul16[c][w[1]],
                         u[2] ^ mul16[c][w[2]], u[3] ^ mul16[c][w[3]])) >= 3 for c in range(1, 16)):
            good_w.append((tw, w))
    wseen = set()
    for tw, w in good_w:
        if tw in wseen: continue
        orb_w = {norm_f16_4(apply_sp4_f16(g, tw)) for g in stab_u}
        wseen |= orb_w
        gens8 = [vec6_to_int(tuple(mul16[p][u[j]] for j in range(4)), p, 0) for p in e4_pow] + \
                [vec6_to_int(tuple(mul16[p][w[j]] for j in range(4)), 0, p) for p in e4_pow]
        H4_B.append(("B", len(H4_B), sz * len(orb_w), gens8))
assert len(H4_B) == 776
print(f"Enumerated 130 Case A2 + 776 Case B = 906 H_4 orbits (Case A1 6-site valid = {valid_A1_total}) in {time.time()-t0:.2f}s")

# --- Fast s=11 coset screener across ALL 22,046 valid codes! ---
CUTS_70 = list(combinations(range(8), 4))
def rot5_cut(A):
    return tuple(sorted(((s + 1) % 5) if s < 5 else s for s in A))
seen_c = set(); CUTS_14 = []
for A in CUTS_70:
    if A in seen_c: continue
    CUTS_14.append(A)
    cur = A
    for _ in range(5):
        seen_c.add(cur); cur = rot5_cut(cur)
assert len(CUTS_14) == 14

def screen_s11_fast(gens11):
    hp_basis = nullspace_basis([symp_swap32(g) for g in gens11], 32)
    h_pivs = rref_basis(gens11)
    q_pivs = list(h_pivs); q_gens = []
    for v in hp_basis:
        w = v
        for pb, pv in q_pivs:
            if (w >> pb) & 1: w ^= pv
        if w:
            pb = w.bit_length() - 1
            q_pivs = [(b, (p ^ w) if ((p >> pb) & 1) else p) for b, p in q_pivs]
            q_pivs.append((pb, w)); q_pivs.sort(reverse=True); q_gens.append(v)
    q_swaps = [symp_swap32(q) for q in q_gens]
    # We also want from_q for empty-coset / singleton witness extraction!
    # Wait: to_q(q_gens[j]) is NOT necessarily e_j unless we build symplectic basis or invert!
    # For fast screening, compute cov & buckets first; ONLY build symplectic basis for witnesses/escapes!
    def to_q(x):
        c = 0
        for i, qs in enumerate(q_swaps):
            if popcount(x & qs) & 1: c |= 1 << i
        return c

    cov = bytearray(1024)
    L_cuts14 = []
    for A in CUTS_70:
        rows16 = [sum(((symp_swap32(g) >> (4 * si)) & 0xF) << (4 * idx_s)
                      for idx_s, si in enumerate(A)) for g in gens11]
        ns16 = nullspace_basis(rows16, 16)
        lb = [to_q(sum(((v16 >> (4 * idx_s)) & 0xF) << (4 * si)
                       for idx_s, si in enumerate(A))) for v16 in ns16]
        span = [0]
        for b in lb: span += [x ^ b for x in span]
        for x in span:
            if x: cov[x] = 1
        if A in CUTS_14:
            L_cuts14.append((A, lb))
    W = [x for x in range(1, 1024) if not cov[x]]
    ncov = sum(cov)
    mh = 1000
    empty_cut = None
    singletons = []
    for A, lb in L_cuts14:
        fn = nullspace_basis(lb, 10)
        buckets = [[] for _ in range(32)]
        for w in W:
            cos = 0
            for i, f in enumerate(fn):
                if popcount(w & f) & 1: cos |= 1 << i
            buckets[cos].append(w)
        for cos in range(1, 32):
            sz_b = len(buckets[cos])
            if sz_b < mh: mh = sz_b
            if sz_b == 0 and empty_cut is None:
                empty_cut = (A, cos)
                return ncov, 0, "EMPTY_COSET", {"cut_A": list(A), "cos_id": cos}
            elif sz_b == 1:
                singletons.append((A, buckets[cos][0]))
    if mh == 1:
        # Check if any two singletons anticommute (need exact omega in quotient, or just lift!)
        return ncov, 1, "SINGLETON", {"n_singletons": len(singletons), "cut_A": list(singletons[0][0])}
    return ncov, mh, "ESCAPE", {}

stats = {"A2": {}, "B": {}}
escapes = []
singletons_list = []
total_valid = 0
n_empty = 0

for kind, h4_idx, orb_sz, gens8 in H4_A2 + H4_B:
    e8 = [0]
    for g in gens8: e8 += [x ^ g for x in e8]
    ok_d0 = {c: min(wt8(v1_5_to_int(c, 0) ^ e) for e in e8) >= 5 for c in range(1, 16)}
    ok_d1 = {c: min(wt8(v1_5_to_int(c, 0) ^ e) for e in e8) >= 4 for c in range(1, 16)}
    for h1_idx, h1 in enumerate(H1_dim3):
        ok = True
        for mask in range(1, 8):
            v = 0
            for k in range(3):
                if (mask >> k) & 1: v ^= h1[k]
            c = v & 0xF; d = (v >> 28) & 0xF
            if (d == 0 and not ok_d0[c]) or (d != 0 and not ok_d1[c]):
                ok = False; break
        if not ok: continue
        total_valid += 1
        gens11 = gens8 + h1
        ncov, mh, verdict, info = screen_s11_fast(gens11)
        stats[kind][verdict] = stats[kind].get(verdict, 0) + 1
        if verdict == "EMPTY_COSET":
            n_empty += 1
        elif verdict == "SINGLETON":
            singletons_list.append({"kind": kind, "h4_idx": h4_idx, "h1_idx": h1_idx, "ncov": ncov, "gens11": gens11})
        else:
            escapes.append({"kind": kind, "h4_idx": h4_idx, "h1_idx": h1_idx, "ncov": ncov, "mh": mh, "gens11": gens11})
    if (h4_idx + 1) % 200 == 0:
        print(f"  progress {kind} {h4_idx+1}: total_valid={total_valid}, empty={n_empty}, sing={len(singletons_list)}, esc={len(escapes)} ({time.time()-t0:.1f}s)")

print(f"DONE in {time.time()-t0:.2f}s! total_valid={total_valid}")
print(f"  Case A2 stats: {stats['A2']}")
print(f"  Case B  stats: {stats['B']}")
print(f"  TOTAL: EMPTY_COSET={n_empty}, SINGLETON={len(singletons_list)}, ESCAPE={len(escapes)}")

out_path = "/Users/projectfrits/math-lab-gemini/work/jg2-s7-le10-and-all12-order5-s11-closure/c5_m2_s11_classification_and_escapes.json.gz"
with gzip.open(out_path, "wt") as f:
    json.dump({
        "valid_A1_6site": valid_A1_total,
        "h4_A2_orbits": len(H4_A2),
        "h4_B_orbits": len(H4_B),
        "total_valid_s11": total_valid,
        "stats": stats,
        "n_empty": n_empty,
        "n_singletons": len(singletons_list),
        "n_escapes": len(escapes),
        "singletons": singletons_list,
        "escapes": escapes,
    }, f)
print("Saved", out_path)
