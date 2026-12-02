#!/usr/bin/env python3
"""
Turn 45 — Complete Exact F_2[C_7] Classification & Unconditional H_9 (a+b=3) Witnesses
Plus Exact Sp(4,2) Order-5 and Order-3 Conjugacy Class Verification.

Pure Python stdlib (zero floats, zero numpy/scipy).
Outputs: c7_all_orbits_and_h9_witnesses.json
"""
import json
import time
from itertools import combinations

t0 = time.time()

# --- Basic symplectic / weight helpers on F_2^4 and F_2^32 ---
def omega4(a, b):
    return (((a >> 0) & (b >> 1)) ^ ((a >> 1) & (b >> 0)) ^
            ((a >> 2) & (b >> 3)) ^ ((a >> 3) & (b >> 2))) & 1

def symp_swap(v):
    return ((v & 0x55555555) << 1) | ((v & 0xaaaaaaaa) >> 1)

def omega32(a, b):
    return (a & symp_swap(b)).bit_count() & 1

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

# --- 1. Enumerate all 720 elements of Sp(4,2) & classify order-5 and order-3 conjugacy classes ---
sp4 = []
for e0 in range(1, 16):
    for e1 in range(1, 16):
        if omega4(e0, e1) != 1:
            continue
        for e2 in range(1, 16):
            if omega4(e0, e2) or omega4(e1, e2):
                continue
            for e3_ in range(1, 16):
                if omega4(e0, e3_) or omega4(e1, e3_) or omega4(e2, e3_) != 1:
                    continue
                sp4.append((e0, e1, e2, e3_))
assert len(sp4) == 720

def apply_sp4_vec(g, v):
    out = 0
    for i in range(4):
        if (v >> i) & 1:
            out ^= g[i]
    return out

def mul_sp4(g, h):
    return tuple(apply_sp4_vec(g, h[i]) for i in range(4))

ID4 = (1, 2, 4, 8)
inv_sp4 = {}
for g in sp4:
    cur = g
    for k in range(1, 10):
        if cur == ID4:
            break
        cur = mul_sp4(cur, g)
    # compute inverse via g^{ord-1}
    p = ID4
    for _ in range(k - 1):
        p = mul_sp4(p, g)
    assert mul_sp4(g, p) == ID4
    inv_sp4[g] = p

def sp4_order(g):
    cur = ID4
    for k in range(1, 100):
        cur = mul_sp4(cur, g)
        if cur == ID4:
            return k
    raise RuntimeError("order > 100")

def sp4_fixed_nonzero(g):
    return sum(1 for v in range(1, 16) if apply_sp4_vec(g, v) == v)

# Check conjugacy classes of orders 5, 3, and verify 0 elements of order 7
ord_counts = {}
ord5_elems = []
ord3_elems = []
for g in sp4:
    o = sp4_order(g)
    ord_counts[o] = ord_counts.get(o, 0) + 1
    if o == 5:
        ord5_elems.append(g)
    elif o == 3:
        ord3_elems.append(g)
assert 7 not in ord_counts

def conj_classes(elems):
    seen = set()
    classes = []
    for x in elems:
        if x in seen:
            continue
        cls = set()
        for g in sp4:
            cls.add(mul_sp4(mul_sp4(g, x), inv_sp4[g]))
        seen |= cls
        classes.append({"size": len(cls), "rep": list(x), "fixed_nz": sp4_fixed_nonzero(x)})
    return classes

ord5_classes = conj_classes(ord5_elems)
ord3_classes = conj_classes(ord3_elems)
print(f"Sp(4,2) order histogram: {sorted(ord_counts.items())}")
print(f"Sp(4,2) order-5 classes: {ord5_classes}")
print(f"Sp(4,2) order-3 classes: {ord3_classes}")

# --- 2. F_2[x]/(x^7-1) = V_1 + V_3 + V_3^* exact tables ---
def poly_mul(a, b):
    res = 0
    for i in range(7):
        if (a >> i) & 1:
            for j in range(7):
                if (b >> j) & 1:
                    res ^= 1 << ((i + j) % 7)
    return res

def poly_recip(p):
    r = 0
    for i in range(7):
        if (p >> i) & 1:
            r ^= 1 << ((7 - i) % 7)
    return r

e1 = 0b1111111
e3 = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 4)
e3s = (1 << 0) | (1 << 3) | (1 << 5) | (1 << 6)
assert poly_mul(e1, e1) == e1
assert poly_mul(e3, e3) == e3
assert poly_mul(e3s, e3s) == e3s
assert poly_mul(e3, e3s) == 0
assert (e1 ^ e3 ^ e3s) == 1

V3_el = [0] * 8
V3s_el = [0] * 8
for c in range(8):
    v = vs = 0
    for k in range(3):
        if (c >> k) & 1:
            v ^= poly_mul(1 << k, e3)
            vs ^= poly_mul(1 << k, e3s)
    V3_el[c] = v
    V3s_el[c] = vs
f8_from_poly = {v: i for i, v in enumerate(V3_el)}
f8s_from_poly = {v: i for i, v in enumerate(V3s_el)}
mul3 = [[f8_from_poly[poly_mul(V3_el[i], V3_el[j])] for j in range(8)] for i in range(8)]
mul3s = [[f8s_from_poly[poly_mul(V3s_el[i], V3s_el[j])] for j in range(8)] for i in range(8)]
one3 = f8_from_poly[e3]
one3s = f8s_from_poly[e3s]
inv3 = [0] * 8
inv3s = [0] * 8
for a in range(1, 8):
    for b in range(1, 8):
        if mul3[a][b] == one3:
            inv3[a] = b
        if mul3s[a][b] == one3s:
            inv3s[a] = b
rec_s2n = [f8_from_poly[poly_recip(V3s_el[j])] for j in range(8)]
e3_pow = [f8_from_poly[poly_mul(1 << k, e3)] for k in range(3)]
e3s_pow = [f8s_from_poly[poly_mul(1 << k, e3s)] for k in range(3)]

def apply_sp4_f8(g, tup):
    out = [0, 0, 0, 0]
    for i in range(4):
        ti = tup[i]
        if ti:
            gi = g[i]
            for j in range(4):
                if (gi >> j) & 1:
                    out[j] ^= ti
    return tuple(out)

def norm_line_3(t):
    for x in t:
        if x:
            ix = inv3[x]
            return tuple(mul3[ix][y] for y in t)
    return t

def norm_line_s(t):
    for x in t:
        if x:
            ix = inv3s[x]
            return tuple(mul3s[ix][y] for y in t)
    return t

def wt_v3(tup):
    return (V3_el[tup[0]] | V3_el[tup[1]] | V3_el[tup[2]] | V3_el[tup[3]]).bit_count()

def wt_v3s(tup):
    return (V3s_el[tup[0]] | V3s_el[tup[1]] | V3s_el[tup[2]] | V3s_el[tup[3]]).bit_count()

def symp_f8(u, v_s):
    r0, r1, r2, r3 = rec_s2n[v_s[0]], rec_s2n[v_s[1]], rec_s2n[v_s[2]], rec_s2n[v_s[3]]
    return mul3[u[0]][r1] ^ mul3[u[1]][r0] ^ mul3[u[2]][r3] ^ mul3[u[3]][r2]

def tup3_to_int(tup):
    res = 0
    for j in range(4):
        m = V3_el[tup[j]]
        for t in range(7):
            if (m >> t) & 1:
                res |= 1 << (4 * t + j)
    return res

def tup3s_to_int(tup):
    res = 0
    for j in range(4):
        m = V3s_el[tup[j]]
        for t in range(7):
            if (m >> t) & 1:
                res |= 1 << (4 * t + j)
    return res

def v1_to_int(c, d):
    res = d << 28
    for t in range(7):
        res |= c << (4 * t)
    return res

# --- 3. Classify 1-dim lines in V_3 and V_3^* (585 total, 570 good -> 3 orbits) ---
all_lines_3 = [t for b0 in range(8) for b1 in range(8) for b2 in range(8) for b3 in range(8)
               for t in [(b0, b1, b2, b3)] if t != (0, 0, 0, 0) and norm_line_3(t) == t]
all_lines_s = [t for b0 in range(8) for b1 in range(8) for b2 in range(8) for b3 in range(8)
               for t in [(b0, b1, b2, b3)] if t != (0, 0, 0, 0) and norm_line_s(t) == t]
assert len(all_lines_3) == 585 and len(all_lines_s) == 585
good_lines_3 = [t for t in all_lines_3 if wt_v3(t) >= 5]
good_lines_s = [t for t in all_lines_s if wt_v3s(t) >= 5]
assert len(good_lines_3) == 570 and len(good_lines_s) == 570

seen = set(); orbits_3 = []
for t in good_lines_3:
    if t in seen: continue
    orb = {norm_line_3(apply_sp4_f8(g, t)) for g in sp4}
    seen |= orb
    orbits_3.append((t, len(orb)))

seen = set(); orbits_s = []
for t in good_lines_s:
    if t in seen: continue
    orb = {norm_line_s(apply_sp4_f8(g, t)) for g in sp4}
    seen |= orb
    orbits_s.append((t, len(orb)))
assert sum(sz for _, sz in orbits_3) == 570
assert sum(sz for _, sz in orbits_s) == 570
print("Good line orbits in V_3^*:", orbits_s)

# --- 4. Classify ALL good (a,b)=(2,0) 2-dim subspaces of V_3 (13 orbits) & prove 0/13 (2,2) ---
# Also verify exact total count of good 2-dim subspaces of V_3!
all_v3_nz = [(a, b, c, d) for a in range(8) for b in range(8) for c in range(8) for d in range(8)
             if (a, b, c, d) != (0, 0, 0, 0)]
all_v3s_nz = list(all_v3_nz)

H3_20_orbs = []
seen20 = set()
for u1, _ in orbits_3:
    for u2 in good_lines_3:
        if u2 == u1: continue
        P = set(); ok = True
        for c1 in range(8):
            for c2 in range(8):
                w = tuple(mul3[c1][u1[j]] ^ mul3[c2][u2[j]] for j in range(4))
                if w != (0, 0, 0, 0) and wt_v3(w) < 5:
                    ok = False; break
                P.add(w)
            if not ok: break
        if not ok: continue
        fP = frozenset(P)
        if fP in seen20: continue
        orb = {frozenset(apply_sp4_f8(g, u) for u in fP) for g in sp4}
        seen20 |= orb
        gens6 = [tup3_to_int(tuple(mul3[p][u1[j]] for j in range(4))) for p in e3_pow] + \
                [tup3_to_int(tuple(mul3[p][u2[j]] for j in range(4))) for p in e3_pow]
        H3_20_orbs.append({"u1": list(u1), "u2": list(u2), "orbit_size": len(orb), "gens6": gens6, "fP": fP})

total_good_20 = sum(x["orbit_size"] for x in H3_20_orbs)
print(f"(2,0) orbits: {len(H3_20_orbs)}, total good 2-dim H_3 in V_3: {total_good_20}")

# Check (2,2) on all 13 orbits: every orbit must have a weight <= 4 word in H_3 + H_3^perp!
valid_22 = 0
w22_witnesses = []
for idx, rec in enumerate(H3_20_orbs):
    u1, u2, fP = tuple(rec["u1"]), tuple(rec["u2"]), rec["fP"]
    perp_s = [v for v in all_v3s_nz if symp_f8(u1, v) == 0 and symp_f8(u2, v) == 0]
    assert len(perp_s) == 63
    wit = None
    for v in perp_s:
        if wt_v3s(v) < 5:
            wit = {"u": [0, 0, 0, 0], "v": list(v), "wt": wt_v3s(v)}
            break
    if wit is None:
        for v in perp_s:
            vb = [V3s_el[v[j]] for j in range(4)]
            for u in fP:
                m = (V3_el[u[0]] ^ vb[0]) | (V3_el[u[1]] ^ vb[1]) | (V3_el[u[2]] ^ vb[2]) | (V3_el[u[3]] ^ vb[3])
                if m.bit_count() < 5:
                    wit = {"u": list(u), "v": list(v), "wt": m.bit_count()}
                    break
            if wit is not None:
                break
    if wit is None:
        valid_22 += 1
    else:
        w22_witnesses.append({"orbit_20_idx": idx, **wit})
assert valid_22 == 0 and len(w22_witnesses) == 13
print(f"(2,2) valid orbits: {valid_22}/13 (all 13 weight<=4 witnesses recorded)")

# --- 5. Classify ALL good (a,b)=(2,1) pairs H_9 (27 orbits) & find unconditional witnesses for ALL 27/27 ---
CUTS_70 = list(combinations(range(8), 4))
def rot7_cut(A):
    return tuple(sorted(((s + 1) % 7) if s < 7 else 7 for s in A))
seen_c = set(); CUTS_10 = []
for A in CUTS_70:
    if A in seen_c: continue
    CUTS_10.append(A)
    cur = A
    for _ in range(7):
        seen_c.add(cur); cur = rot7_cut(cur)
assert len(CUTS_10) == 10

def certify_h9_unconditional(gens9):
    """Find either an empty 4-site coset (A, c) OR two anticommuting singleton-coset Paulis."""
    # Verify isotropy and d_min >= 5
    for a in gens9:
        for b in gens9:
            assert omega32(a, b) == 0
    elems9 = [0]
    for g in gens9:
        elems9 += [x ^ g for x in elems9]
    assert len(elems9) == 512 and all(x == 0 or wt8(x) >= 5 for x in elems9)
    # Quotient H^perp / H (n = 7, 14 bits)
    hp_basis = nullspace_basis([symp_swap(g) for g in gens9], 32)
    h_pivs = rref_basis(gens9)
    q_pivs = list(h_pivs); q_gens = []
    for v in hp_basis:
        w = v
        for pb, pv in q_pivs:
            if (w >> pb) & 1: w ^= pv
        if w:
            pb = w.bit_length() - 1
            q_pivs = [(b, (p ^ w) if ((p >> pb) & 1) else p) for b, p in q_pivs]
            q_pivs.append((pb, w)); q_pivs.sort(reverse=True); q_gens.append(v)
    assert len(q_gens) == 14
    rem = list(q_gens); sbasis = []
    while rem:
        u = rem.pop(0)
        v_idx = next(i for i, w in enumerate(rem) if omega32(u, w) == 1)
        v = rem.pop(v_idx)
        sbasis.extend([u, v])
        rem = [w ^ (u if omega32(w, v) else 0) ^ (v if omega32(w, u) else 0) for w in rem]
    swaps_inter = []
    for i in range(7):
        swaps_inter.append(symp_swap(sbasis[2 * i + 1]))
        swaps_inter.append(symp_swap(sbasis[2 * i]))
    def to_q(x):
        c = 0
        for i, qs in enumerate(swaps_inter):
            if (x & qs).bit_count() & 1: c |= 1 << i
        return c
    def from_q(c):
        x = 0
        for i in range(14):
            if (c >> i) & 1: x ^= sbasis[i]
        return x

    cov = bytearray(1 << 14)
    L_cuts = []
    for A in CUTS_70:
        rows16 = [sum(((symp_swap(g) >> (4 * si)) & 0xF) << (4 * idx_s) for idx_s, si in enumerate(A)) for g in gens9]
        ns16 = nullspace_basis(rows16, 16)
        assert len(ns16) == 7
        lb = [to_q(sum(((v16 >> (4 * idx_s)) & 0xF) << (4 * si) for idx_s, si in enumerate(A))) for v16 in ns16]
        span = [0]
        for b in lb: span += [x ^ b for x in span]
        for x in span:
            if x: cov[x] = 1
        if A in CUTS_10:
            L_cuts.append((A, lb))
    W = [x for x in range(1, 1 << 14) if not cov[x]]
    # Search for empty coset first
    singletons = []
    for A, lb in L_cuts:
        fn = nullspace_basis(lb, 14)
        buckets = [[] for _ in range(128)]
        for w in W:
            cos = 0
            for k, f in enumerate(fn):
                if (w & f).bit_count() & 1: cos |= 1 << k
            buckets[cos].append(w)
        for cos in range(1, 128):
            if len(buckets[cos]) == 0:
                # Find an explicit representative c32 in H^perp whose coset is cos!
                # Pick any x in 0..16383 with cos(x) == cos
                c_q = 0
                for x in range(1, 1 << 14):
                    cc = 0
                    for k, f in enumerate(fn):
                        if (x & f).bit_count() & 1: cc |= 1 << k
                    if cc == cos:
                        c_q = x; break
                return {
                    "type": "EMPTY_COSET",
                    "ncov": int(sum(cov)),
                    "cut_A": list(A),
                    "coset_rep_32": from_q(c_q),
                }
            elif len(buckets[cos]) == 1:
                q_val = buckets[cos][0]
                singletons.append((A, q_val, from_q(q_val)))
    # Otherwise find two anticommuting singleton-forced Paulis!
    for i in range(len(singletons)):
        for j in range(i + 1, len(singletons)):
            A1, q1, q1_32 = singletons[i]
            A2, q2, q2_32 = singletons[j]
            if omega32(q1_32, q2_32) == 1:
                return {
                    "type": "ANTICOMMUTING_SINGLETONS",
                    "ncov": int(sum(cov)),
                    "cut_A1": list(A1),
                    "q1_32": q1_32,
                    "cut_A2": list(A2),
                    "q2_32": q2_32,
                }
    raise RuntimeError("H_9 orbit not closed!")

H9_27_orbs = []
total_good_21_pairs = 0
for v_s, line_orb_sz in orbits_s:
    stab = [g for g in sp4 if norm_line_s(apply_sp4_f8(g, v_s)) == v_s]
    assert len(stab) * line_orb_sz == 720
    perp = [u for u in all_v3_nz if symp_f8(u, v_s) == 0]
    assert len(perp) == 511
    basis = []; span = {(0, 0, 0, 0)}
    for u in perp:
        if u not in span:
            basis.append(u)
            ns = set()
            for s in span:
                for c in range(8):
                    cu = tuple(mul3[c][u[j]] for j in range(4))
                    ns.add(tuple(s[j] ^ cu[j] for j in range(4)))
            span = ns
            if len(basis) == 3: break
    good_planes = []
    vs_bits = [V3s_el[v_s[j]] for j in range(4)]
    for h0 in range(8):
        for h1 in range(8):
            for h2 in range(8):
                h = (h0, h1, h2)
                if h == (0, 0, 0) or next(y for y in h if y != 0) != one3: continue
                H3 = []
                for c0 in range(8):
                    for c1 in range(8):
                        for c2 in range(8):
                            if (mul3[h[0]][c0] ^ mul3[h[1]][c1] ^ mul3[h[2]][c2]) == 0:
                                u = tuple(mul3[c0][basis[0][j]] ^ mul3[c1][basis[1][j]] ^ mul3[c2][basis[2][j]] for j in range(4))
                                H3.append(u)
                if any(u != (0, 0, 0, 0) and wt_v3(u) < 5 for u in H3): continue
                if any(((V3_el[u[0]] ^ vs_bits[0]) | (V3_el[u[1]] ^ vs_bits[1]) |
                        (V3_el[u[2]] ^ vs_bits[2]) | (V3_el[u[3]] ^ vs_bits[3])).bit_count() < 5 for u in H3):
                    continue
                good_planes.append(frozenset(H3))
    total_good_21_pairs += line_orb_sz * len(good_planes)
    pseen = set()
    for P in good_planes:
        if P in pseen: continue
        orb = {frozenset(apply_sp4_f8(g, u) for u in P) for g in stab}
        pseen |= orb
        p_basis = []; p_span = {(0, 0, 0, 0)}
        for u in sorted(P):
            if u not in p_span:
                p_basis.append(u)
                ns = set()
                for s in p_span:
                    for c in range(8):
                        cu = tuple(mul3[c][u[j]] for j in range(4))
                        ns.add(tuple(s[j] ^ cu[j] for j in range(4)))
                p_span = ns
                if len(p_basis) == 2: break
        gens9 = [tup3s_to_int(tuple(mul3s[p][v_s[j]] for j in range(4))) for p in e3s_pow]
        for u in p_basis:
            gens9.extend(tup3_to_int(tuple(mul3[p][u[j]] for j in range(4))) for p in e3_pow)
        wit = certify_h9_unconditional(gens9)
        H9_27_orbs.append({
            "idx": len(H9_27_orbs),
            "v_s": list(v_s),
            "p_basis": [list(u) for u in p_basis],
            "pair_orbit_size": line_orb_sz * len(orb),
            "gens9": gens9,
            "witness": wit,
        })

assert len(H9_27_orbs) == 27
assert sum(x["pair_orbit_size"] for x in H9_27_orbs) == total_good_21_pairs
n_empty = sum(1 for x in H9_27_orbs if x["witness"]["type"] == "EMPTY_COSET")
n_anti = sum(1 for x in H9_27_orbs if x["witness"]["type"] == "ANTICOMMUTING_SINGLETONS")
print(f"(2,1) H_9 orbits: {len(H9_27_orbs)} (total pairs {total_good_21_pairs}): {n_empty} EMPTY_COSET + {n_anti} ANTICOMMUTING_SINGLETONS")

# --- 6. Classify ALL good (a,b)=(1,1) pairs (60 orbits) & build all 73 s=10 Branch-2 orbits ---
H3_11_orbs = []
total_good_11_pairs = 0
for v_s, line_orb_sz in orbits_s:
    stab = [g for g in sp4 if norm_line_s(apply_sp4_f8(g, v_s)) == v_s]
    vs_bits = [V3s_el[v_s[j]] for j in range(4)]
    good_u = []
    for u in good_lines_3:
        if symp_f8(u, v_s) != 0: continue
        ok = True
        for c in range(1, 8):
            cu = tuple(mul3[c][u[j]] for j in range(4))
            m = ((V3_el[cu[0]] ^ vs_bits[0]) | (V3_el[cu[1]] ^ vs_bits[1]) |
                 (V3_el[cu[2]] ^ vs_bits[2]) | (V3_el[cu[3]] ^ vs_bits[3]))
            if m.bit_count() < 5:
                ok = False; break
        if ok:
            good_u.append(u)
    total_good_11_pairs += line_orb_sz * len(good_u)
    pseen = set()
    for u in good_u:
        if u in pseen: continue
        orb = {norm_line_3(apply_sp4_f8(g, u)) for g in stab}
        pseen |= orb
        gens6 = [tup3s_to_int(tuple(mul3s[p][v_s[j]] for j in range(4))) for p in e3s_pow] + \
                [tup3_to_int(tuple(mul3[p][u[j]] for j in range(4))) for p in e3_pow]
        H3_11_orbs.append({
            "v_s": list(v_s),
            "u": list(u),
            "pair_orbit_size": line_orb_sz * len(orb),
            "gens6": gens6,
        })

assert len(H3_11_orbs) == 60
assert sum(x["pair_orbit_size"] for x in H3_11_orbs) == total_good_11_pairs
print(f"(1,1) orbits: {len(H3_11_orbs)} (total pairs {total_good_11_pairs})")

# Build all 73 s=10 Branch-2 codes (H_1 = graph of id: F_const -> F_7, unique up to Sp(4,2)_7!)
H1_dim4 = [v1_to_int(1 << k, 1 << k) for k in range(4)]
s10_73_orbs = []
for i, rec in enumerate(H3_20_orbs):
    gens10 = rec["gens6"] + H1_dim4
    # Verify isotropy and d_min >= 5 directly on all 1024 codewords
    for a in gens10:
        for b in gens10:
            assert omega32(a, b) == 0
    el = [0]
    for g in gens10: el += [x ^ g for x in el]
    assert len(el) == 1024 and all(x == 0 or wt8(x) >= 5 for x in el)
    s10_73_orbs.append({
        "id": f"20_{i:02d}",
        "kind": "(2,0)",
        "sub_idx": i,
        "orbit_size": rec["orbit_size"],
        "u1": rec["u1"],
        "u2": rec["u2"],
        "gens10": gens10,
    })

for i, rec in enumerate(H3_11_orbs):
    gens10 = rec["gens6"] + H1_dim4
    for a in gens10:
        for b in gens10:
            assert omega32(a, b) == 0
    el = [0]
    for g in gens10: el += [x ^ g for x in el]
    assert len(el) == 1024 and all(x == 0 or wt8(x) >= 5 for x in el)
    s10_73_orbs.append({
        "id": f"11_{i:02d}",
        "kind": "(1,1)",
        "sub_idx": i,
        "orbit_size": rec["pair_orbit_size"],
        "v_s": rec["v_s"],
        "u": rec["u"],
        "gens10": gens10,
    })

assert len(s10_73_orbs) == 73

out = {
    "sp4_order": 720,
    "sp4_order_histogram": {str(k): v for k, v in sorted(ord_counts.items())},
    "sp4_order5_classes": ord5_classes,
    "sp4_order3_classes": ord3_classes,
    "c7_good_lines_count": 570,
    "c7_good_line_orbits_v3s": [{"rep": list(t), "size": sz} for t, sz in orbits_s],
    "c7_20_orbits_count": len(H3_20_orbs),
    "c7_20_total_good_planes": total_good_20,
    "c7_22_valid_count": valid_22,
    "c7_22_weight_le4_witnesses": w22_witnesses,
    "c7_21_h9_orbits_count": len(H9_27_orbs),
    "c7_21_total_good_pairs": total_good_21_pairs,
    "c7_21_empty_coset_count": n_empty,
    "c7_21_anticommuting_singleton_count": n_anti,
    "c7_21_h9_orbits": H9_27_orbs,
    "c7_11_orbits_count": len(H3_11_orbs),
    "c7_11_total_good_pairs": total_good_11_pairs,
    "c7_s10_branch2_orbits": s10_73_orbs,
    "elapsed_sec": round(time.time() - t0, 3),
}

out_path = "/Users/projectfrits/math-lab-gemini/work/jg2-unconditional-c7-s10-and-prime-sym-stabilizer-bounds/c7_all_orbits_and_h9_witnesses.json"
with open(out_path, "w") as f:
    json.dump(out, f, indent=2)
print(f"Wrote {out_path} in {time.time() - t0:.2f}s")
