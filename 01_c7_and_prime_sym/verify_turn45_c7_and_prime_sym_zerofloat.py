#!/usr/bin/env python3
"""
Turn 45 — 100% Pure-Stdlib Arbitrary-Precision Python `int` Zero-Float Master Verifier
for:
  - Unconditional C_7 Binary Stabilizer Obstruction s_{C_7}(psi) <= 9 for AME(8,4)
    (ZERO Statement V, ZERO special.pkl, ZERO floats, ZERO numpy/scipy)
  - Exact Sp(4,2) Order-5 and Order-3 Conjugacy Class Verification

Self-audits its own AST (stdlib only, 0 float literals, 0 true-div '/' ops) and
verifies 4/4 negative tamper controls.
"""
import ast
import gzip
import hashlib
import json
import os
import sys
import time
from itertools import combinations

# --- 0. Self-AST Zero-Float / Pure-Stdlib Audit ---
ALLOWED_IMPORTS = {
    "ast", "gzip", "hashlib", "json", "os", "sys", "time", "itertools",
}

def audit_self_ast(path):
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    float_lits = 0
    true_divs = 0
    imports = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                imports.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                imports.add(node.module.split(".")[0])
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Div):
            true_divs += 1
    bad_imp = imports - ALLOWED_IMPORTS
    assert not bad_imp, f"Forbidden imports: {bad_imp}"
    assert float_lits == 0, f"Found {float_lits} float literals"
    assert true_divs == 0, f"Found {true_divs} true-division '/' ops"
    return {"imports": sorted(imports), "float_literals": float_lits, "true_div_ops": true_divs}

# --- Pure-int bit/symplectic utilities (compatible with Python 3.9.6 & 3.14.7) ---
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

def symp_swap12(x):
    return ((x & 0x555) << 1) | ((x & 0xaaa) >> 1)

SWAP12 = [symp_swap12(i) for i in range(4096)]
Y_EVEN12 = []
ALPHA12 = []
for _i in range(4096):
    _yc = 0
    for _k in range(6):
        if ((_i >> (2 * _k)) & 1) and ((_i >> (2 * _k + 1)) & 1):
            _yc += 1
    _ev = ((_yc & 1) == 0)
    Y_EVEN12.append(_ev)
    ALPHA12.append(1 if _ev else -1)
assert sum(1 for e in Y_EVEN12 if e) == 2080

def symp_fwht_pureint(vec):
    """Exact arbitrary-precision Python int symplectic FWHT on Z^4096."""
    a = [vec[SWAP12[i]] for i in range(4096)]
    h = 1
    while h < 4096:
        step = h << 1
        for base in range(0, 4096, step):
            for j in range(base, base + h):
                x = a[j]
                y = a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h = step
    return a

CUTS_70 = list(combinations(range(8), 4))

def verify_h9_witness_direct(gens9, wit):
    """Independently verify isotropy, d_min>=5, and empty-coset or anticommuting-singleton witness."""
    assert len(gens9) == 9
    for a in gens9:
        for b in gens9:
            assert omega32(a, b) == 0
    el = [0]
    for g in gens9:
        el += [x ^ g for x in el]
    assert len(el) == 512 and len(set(el)) == 512
    assert all(x == 0 or wt8(x) >= 5 for x in el)

    hp_basis = nullspace_basis([symp_swap32(g) for g in gens9], 32)
    h_pivs = rref_basis(gens9)
    q_pivs = list(h_pivs)
    q_gens = []
    for v in hp_basis:
        w = v
        for pb, pv in q_pivs:
            if (w >> pb) & 1:
                w ^= pv
        if w:
            pb = w.bit_length() - 1
            q_pivs = [(b, (p ^ w) if ((p >> pb) & 1) else p) for b, p in q_pivs]
            q_pivs.append((pb, w))
            q_pivs.sort(reverse=True)
            q_gens.append(v)
    assert len(q_gens) == 14
    q_swaps = [symp_swap32(q) for q in q_gens]

    def to_q(x):
        c = 0
        for i, qs in enumerate(q_swaps):
            if popcount(x & qs) & 1:
                c |= 1 << i
        return c

    cov = bytearray(1 << 14)
    cut_map = {}
    for A in CUTS_70:
        rows16 = [sum(((symp_swap32(g) >> (4 * si)) & 0xF) << (4 * idx_s)
                      for idx_s, si in enumerate(A)) for g in gens9]
        ns16 = nullspace_basis(rows16, 16)
        assert len(ns16) == 7
        lb = [to_q(sum(((v16 >> (4 * idx_s)) & 0xF) << (4 * si)
                       for idx_s, si in enumerate(A))) for v16 in ns16]
        span = [0]
        for b in lb:
            span += [x ^ b for x in span]
        for x in span:
            if x:
                cov[x] = 1
        cut_map[tuple(A)] = span
    assert sum(cov) == wit["ncov"]

    if wit["type"] == "EMPTY_COSET":
        A = tuple(wit["cut_A"])
        c32 = wit["coset_rep_32"]
        # Verify c32 in H^perp
        assert all(omega32(c32, g) == 0 for g in gens9), "coset_rep not in H^perp"
        cq = to_q(c32)
        L_span = cut_map[A]
        assert cq not in set(L_span), "coset_rep lies in L_A (trivial coset)"
        # Every element cq ^ l (l in L_span) must be covered!
        for l in L_span:
            assert cov[cq ^ l] == 1, "uncovered element found in allegedly empty coset!"
        return "EMPTY_COSET"
    elif wit["type"] == "ANTICOMMUTING_SINGLETONS":
        A1 = tuple(wit["cut_A1"])
        q1_32 = wit["q1_32"]
        A2 = tuple(wit["cut_A2"])
        q2_32 = wit["q2_32"]
        assert all(omega32(q1_32, g) == 0 for g in gens9)
        assert all(omega32(q2_32, g) == 0 for g in gens9)
        assert omega32(q1_32, q2_32) == 1, "singleton pair does not anticommute!"
        for A, q32 in [(A1, q1_32), (A2, q2_32)]:
            qq = to_q(q32)
            L_span = cut_map[A]
            assert qq not in set(L_span), "singleton lies in L_A"
            uncov = [qq ^ l for l in L_span if not cov[qq ^ l]]
            assert uncov == [qq], f"coset not singleton: {len(uncov)} uncovered"
        return "ANTICOMMUTING_SINGLETONS"
    else:
        raise ValueError(f"Unknown witness type: {wit['type']}")

def verify_s10_exactz_cert(cert):
    """Independently verify isotropy, d_min>=5, symplectic basis, covered set, and exact-Z dual cert."""
    gens10 = cert["gens10"]
    sbasis = cert["sbasis"]
    assert len(gens10) == 10 and len(sbasis) == 12
    # Check isotropy and d_min >= 5 on all 1024 words
    for a in gens10:
        for b in gens10:
            assert omega32(a, b) == 0
    el = [0]
    for g in gens10:
        el += [x ^ g for x in el]
    assert len(el) == 1024 and len(set(el)) == 1024
    assert all(x == 0 or wt8(x) >= 5 for x in el)

    # Check sbasis lies in H^perp and forms a standard symplectic basis (X_i, Z_i)
    for v in sbasis:
        assert all(omega32(v, g) == 0 for g in gens10)
    for i in range(12):
        for j in range(12):
            expected = 1 if (i ^ j) == 1 else 0
            assert omega32(sbasis[i], sbasis[j]) == expected

    swaps_inter = []
    for i in range(6):
        swaps_inter.append(symp_swap32(sbasis[2 * i + 1]))
        swaps_inter.append(symp_swap32(sbasis[2 * i]))

    def to_q(x):
        c = 0
        for i, qs in enumerate(swaps_inter):
            if popcount(x & qs) & 1:
                c |= 1 << i
        return c

    cov = bytearray(4096)
    for A in CUTS_70:
        rows16 = [sum(((symp_swap32(g) >> (4 * si)) & 0xF) << (4 * idx_s)
                      for idx_s, si in enumerate(A)) for g in gens10]
        ns16 = nullspace_basis(rows16, 16)
        assert len(ns16) == 6
        lb = [to_q(sum(((v16 >> (4 * idx_s)) & 0xF) << (4 * si)
                       for idx_s, si in enumerate(A))) for v16 in ns16]
        span = [0]
        for b in lb:
            span += [x ^ b for x in span]
        for x in span:
            if x:
                cov[x] = 1
    assert sum(cov) == cert["ncov"]

    u = [0] * 4096
    for idx, val in cert["u_sparse"]:
        assert isinstance(idx, int) and isinstance(val, int)
        u[idx] = val
    y = [0] * 4096
    for idx, val in cert["y_sparse"]:
        assert isinstance(idx, int) and isinstance(val, int)
        y[idx] = val

    if cert["cert_type"] == "EXACTZ_MACWILLIAMS":
        assert len(cert["y_sparse"]) == 0
    elif cert["cert_type"] == "EXACTZ_MACWILLIAMS_ARF":
        for a in range(4096):
            if Y_EVEN12[a]:
                assert y[a] >= 0, f"Negative y on even-Y index {a}: {y[a]}"
    else:
        raise ValueError(f"Unknown cert_type: {cert['cert_type']}")

    Fu = symp_fwht_pureint(u)
    if cert["cert_type"] == "EXACTZ_MACWILLIAMS":
        g = [Fu[a] - 64 * u[a] for a in range(4096)]
    else:
        Fy = symp_fwht_pureint(y)
        g = [(Fu[a] - 64 * u[a]) - ALPHA12[a] * Fy[a] for a in range(4096)]

    assert g[0] > 0, f"g[0] = {g[0]} <= 0"
    min_gW = min(g[a] for a in range(1, 4096) if not cov[a])
    assert min_gW >= 0, f"min_gW = {min_gW} < 0"
    assert g[0] == cert["g0"] and min_gW == cert["min_gW"]
    return g[0], min_gW

def main():
    t0 = time.time()
    self_path = os.path.abspath(__file__)
    ast_info = audit_self_ast(self_path)
    base_dir = os.path.dirname(self_path)

    # --- Part 1: Re-enumerate Sp(4,2) & prime-order conjugacy classes ---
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
    ord_hist = {}
    ord5 = []
    ord3 = []
    for g in sp4:
        cur = ID4
        for k in range(1, 10):
            cur = mul_sp4(cur, g)
            if cur == ID4:
                ord_hist[k] = ord_hist.get(k, 0) + 1
                p = ID4
                for _ in range(k - 1):
                    p = mul_sp4(p, g)
                assert mul_sp4(g, p) == ID4
                inv_sp4[g] = p
                if k == 5: ord5.append(g)
                if k == 3: ord3.append(g)
                break
    assert ord_hist == {1: 1, 2: 75, 3: 80, 4: 180, 5: 144, 6: 240}
    assert 7 not in ord_hist

    def conj_summary(elems):
        seen = set()
        res = []
        for x in elems:
            if x in seen: continue
            cls = {mul_sp4(mul_sp4(g, x), inv_sp4[g]) for g in sp4}
            seen |= cls
            fix = sum(1 for v in range(1, 16) if apply_sp4_vec(x, v) == v)
            res.append((len(cls), fix))
        res.sort()
        return res

    assert conj_summary(ord5) == [(144, 0)]
    assert conj_summary(ord3) == [(40, 0), (40, 3)]

    # --- Part 2: F_2[C_7] algebra, a<=2/b<=2 exhaustive F_8^4 check, & orbit re-enumeration ---
    # Exhaustive check: every 4-tuple in F_8^4 has a nonzero F_2-dependency
    dep_ok = 0
    for a0 in range(8):
        for a1 in range(8):
            for a2 in range(8):
                for a3 in range(8):
                    found = False
                    for mask in range(1, 16):
                        s = 0
                        if mask & 1: s ^= a0
                        if mask & 2: s ^= a1
                        if mask & 4: s ^= a2
                        if mask & 8: s ^= a3
                        if s == 0:
                            found = True
                            break
                    assert found
                    dep_ok += 1
    assert dep_ok == 4096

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

    e3 = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 4)
    e3s = (1 << 0) | (1 << 3) | (1 << 5) | (1 << 6)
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
            if mul3[a][b] == one3: inv3[a] = b
            if mul3s[a][b] == one3s: inv3s[a] = b
    rec_s2n = [f8_from_poly[poly_recip(V3s_el[j])] for j in range(8)]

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
        return popcount(V3_el[tup[0]] | V3_el[tup[1]] | V3_el[tup[2]] | V3_el[tup[3]])

    def wt_v3s(tup):
        return popcount(V3s_el[tup[0]] | V3s_el[tup[1]] | V3s_el[tup[2]] | V3s_el[tup[3]])

    def symp_f8(u, v_s):
        r0, r1, r2, r3 = rec_s2n[v_s[0]], rec_s2n[v_s[1]], rec_s2n[v_s[2]], rec_s2n[v_s[3]]
        return mul3[u[0]][r1] ^ mul3[u[1]][r0] ^ mul3[u[2]][r3] ^ mul3[u[3]][r2]

    good_lines_3 = [t for b0 in range(8) for b1 in range(8) for b2 in range(8) for b3 in range(8)
                    for t in [(b0, b1, b2, b3)] if t != (0, 0, 0, 0) and norm_line_3(t) == t and wt_v3(t) >= 5]
    good_lines_s = [t for b0 in range(8) for b1 in range(8) for b2 in range(8) for b3 in range(8)
                    for t in [(b0, b1, b2, b3)] if t != (0, 0, 0, 0) and norm_line_s(t) == t and wt_v3s(t) >= 5]
    assert len(good_lines_3) == 570 and len(good_lines_s) == 570

    seen = set(); orbits_3 = []
    for t in good_lines_3:
        if t in seen: continue
        orb = {norm_line_3(apply_sp4_f8(g, t)) for g in sp4}
        seen |= orb; orbits_3.append((t, len(orb)))
    seen = set(); orbits_s = []
    for t in good_lines_s:
        if t in seen: continue
        orb = {norm_line_s(apply_sp4_f8(g, t)) for g in sp4}
        seen |= orb; orbits_s.append((t, len(orb)))
    assert sorted(sz for _, sz in orbits_3) == [90, 120, 360]
    assert sorted(sz for _, sz in orbits_s) == [90, 120, 360]

    # Re-enumerate (2,0) orbits & verify 0/13 (2,2)
    all_v3_nz = [(a, b, c, d) for a in range(8) for b in range(8) for c in range(8) for d in range(8)
                 if (a, b, c, d) != (0, 0, 0, 0)]
    seen20 = set(); orb20_sizes = []; valid_22 = 0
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
            orb20_sizes.append(len(orb))
            perp_s = [v for v in all_v3_nz if symp_f8(u1, v) == 0 and symp_f8(u2, v) == 0]
            assert len(perp_s) == 63
            has_low = any(wt_v3s(v) < 5 for v in perp_s)
            if not has_low:
                for v in perp_s:
                    vb = [V3s_el[v[j]] for j in range(4)]
                    for u in fP:
                        if popcount((V3_el[u[0]] ^ vb[0]) | (V3_el[u[1]] ^ vb[1]) |
                                    (V3_el[u[2]] ^ vb[2]) | (V3_el[u[3]] ^ vb[3])) < 5:
                            has_low = True; break
                    if has_low: break
            if not has_low:
                valid_22 += 1
    assert len(orb20_sizes) == 13 and sum(orb20_sizes) == 3720 and valid_22 == 0

    # Re-verify total (2,1) and (1,1) orbit counts
    count_21_orbs = 0; sum_21 = 0
    count_11_orbs = 0; sum_11 = 0
    for v_s, line_sz in orbits_s:
        stab = [g for g in sp4 if norm_line_s(apply_sp4_f8(g, v_s)) == v_s]
        vs_bits = [V3s_el[v_s[j]] for j in range(4)]
        # (1,1)
        good_u = []
        for u in good_lines_3:
            if symp_f8(u, v_s) != 0: continue
            if all(popcount((V3_el[mul3[c][u[0]]] ^ vs_bits[0]) |
                            (V3_el[mul3[c][u[1]]] ^ vs_bits[1]) |
                            (V3_el[mul3[c][u[2]]] ^ vs_bits[2]) |
                            (V3_el[mul3[c][u[3]]] ^ vs_bits[3])) >= 5 for c in range(1, 8)):
                good_u.append(u)
        pseen = set()
        for u in good_u:
            if u in pseen: continue
            orb = {norm_line_3(apply_sp4_f8(g, u)) for g in stab}
            pseen |= orb; count_11_orbs += 1; sum_11 += line_sz * len(orb)
        # (2,1)
        perp = [u for u in all_v3_nz if symp_f8(u, v_s) == 0]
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
                                    H3.append(tuple(mul3[c0][basis[0][j]] ^ mul3[c1][basis[1][j]] ^ mul3[c2][basis[2][j]] for j in range(4)))
                    if any(u != (0, 0, 0, 0) and wt_v3(u) < 5 for u in H3): continue
                    if any(popcount((V3_el[u[0]] ^ vs_bits[0]) | (V3_el[u[1]] ^ vs_bits[1]) |
                                    (V3_el[u[2]] ^ vs_bits[2]) | (V3_el[u[3]] ^ vs_bits[3])) < 5 for u in H3): continue
                    good_planes.append(frozenset(H3))
        pseen = set()
        for P in good_planes:
            if P in pseen: continue
            orb = {frozenset(apply_sp4_f8(g, u) for u in P) for g in stab}
            pseen |= orb; count_21_orbs += 1; sum_21 += line_sz * len(orb)
    assert count_21_orbs == 27 and sum_21 == 19440
    assert count_11_orbs == 60 and sum_11 == 38880

    # --- Part 3: Verify ALL 27/27 H_9 unconditional exclusion witnesses ---
    with open(os.path.join(base_dir, "c7_all_orbits_and_h9_witnesses.json"), "r", encoding="utf-8") as f:
        h9_data = json.load(f)
    h9_list = h9_data["c7_21_h9_orbits"]
    assert len(h9_list) == 27
    assert sum(x["pair_orbit_size"] for x in h9_list) == 19440
    n_empty = 0; n_anti = 0
    for rec in h9_list:
        kind = verify_h9_witness_direct(rec["gens9"], rec["witness"])
        if kind == "EMPTY_COSET": n_empty += 1
        else: n_anti += 1
    assert n_empty == 22 and n_anti == 5

    # --- Part 4: Verify ALL 73/73 C_7 s=10 Branch-2 exact-Z certificates ---
    with gzip.open(os.path.join(base_dir, "c7_s10_all73_exactz_certs.json.gz"), "rt", encoding="utf-8") as f:
        cert_data = json.load(f)
    certs = cert_data["certs"]
    assert len(certs) == 73
    # Verify exact match of orbit generators against h9_data["c7_s10_branch2_orbits"]!
    expected_s10 = {x["id"]: (x["gens10"], x["orbit_size"]) for x in h9_data["c7_s10_branch2_orbits"]}
    assert len(expected_s10) == 73
    seen_ids = set()
    n_mw = 0; n_arf = 0
    min_g0 = 10**18; min_gW_all = 10**18
    for c in certs:
        oid = c["id"]
        assert oid in expected_s10 and oid not in seen_ids
        seen_ids.add(oid)
        assert c["gens10"] == expected_s10[oid][0]
        assert c["orbit_size"] == expected_s10[oid][1]
        g0, mgW = verify_s10_exactz_cert(c)
        if g0 < min_g0: min_g0 = g0
        if mgW < min_gW_all: min_gW_all = mgW
        if c["cert_type"] == "EXACTZ_MACWILLIAMS": n_mw += 1
        else: n_arf += 1
    assert n_mw == 66 and n_arf == 7 and len(seen_ids) == 73

    # --- Part 5: 4/4 Negative Tamper Controls ---
    tampers = {}
    # Tamper 1: Corrupt empty-coset witness (replace coset_rep_32 with 0 -> trivial coset)
    bad1 = dict(h9_list[0]["witness"], coset_rep_32=0)
    try:
        verify_h9_witness_direct(h9_list[0]["gens9"], bad1)
        raise RuntimeError("Tamper 1 NOT rejected!")
    except AssertionError:
        tampers["tamper1_empty_coset_rejected"] = True

    # Tamper 2: Corrupt anticommuting-singleton witness (q2_32 = q1_32 -> commuting)
    anti_rec = next(x for x in h9_list if x["witness"]["type"] == "ANTICOMMUTING_SINGLETONS")
    bad2 = dict(anti_rec["witness"], q2_32=anti_rec["witness"]["q1_32"])
    try:
        verify_h9_witness_direct(anti_rec["gens9"], bad2)
        raise RuntimeError("Tamper 2 NOT rejected!")
    except AssertionError:
        tampers["tamper2_anticomm_pair_rejected"] = True

    # Tamper 3: Corrupt pure MacWilliams cert (perturb u[0] by +100000 so g[0] becomes negative)
    mw_rec = next(c for c in certs if c["cert_type"] == "EXACTZ_MACWILLIAMS")
    bad3 = dict(mw_rec)
    bad3["u_sparse"] = [[i, (v + 100000 if i == 0 else v)] for i, v in mw_rec["u_sparse"]]
    try:
        verify_s10_exactz_cert(bad3)
        raise RuntimeError("Tamper 3 NOT rejected!")
    except AssertionError:
        tampers["tamper3_macwilliams_cert_rejected"] = True

    # Tamper 4: Corrupt MacWilliams+Arf cert (set even-Y y[0] = -1)
    arf_rec = next(c for c in certs if c["cert_type"] == "EXACTZ_MACWILLIAMS_ARF")
    bad4 = dict(arf_rec)
    bad4["y_sparse"] = [[0, -1]] + [[i, v] for i, v in arf_rec["y_sparse"] if i != 0]
    try:
        verify_s10_exactz_cert(bad4)
        raise RuntimeError("Tamper 4 NOT rejected!")
    except AssertionError:
        tampers["tamper4_arf_evenY_neg_rejected"] = True

    elapsed_ms = int((time.time() - t0) * 1000)
    receipt = {
        "status": "ALL_TURN45_ZEROFLOAT_CHECKS_PASSED",
        "ast_audit": ast_info,
        "sp4_order": 720,
        "sp4_order_histogram": {str(k): v for k, v in sorted(ord_hist.items())},
        "sp4_order5_classes": [[144, 0]],
        "sp4_order3_classes": [[40, 0], [40, 3]],
        "f8_four_elem_dep_checked": dep_ok,
        "c7_good_lines_count": 570,
        "c7_good_line_orbit_sizes": [90, 120, 360],
        "c7_20_orbits": 13,
        "c7_20_total_planes": 3720,
        "c7_22_valid_orbits": 0,
        "c7_21_h9_orbits": 27,
        "c7_21_total_pairs": 19440,
        "c7_21_empty_coset_verified": n_empty,
        "c7_21_anticommuting_singleton_verified": n_anti,
        "c7_11_orbits": 60,
        "c7_11_total_pairs": 38880,
        "c7_s10_branch2_orbits_verified": 73,
        "c7_s10_exactz_macwilliams": n_mw,
        "c7_s10_exactz_macwilliams_arf": n_arf,
        "c7_s10_min_g0": min_g0,
        "c7_s10_min_gW": min_gW_all,
        "tamper_controls": tampers,
        "tamper_controls_passed": 4,
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))
    print(f"# elapsed_ms={elapsed_ms} python={sys.version.split()[0]}", file=sys.stderr)

if __name__ == "__main__":
    main()
