#!/usr/bin/env python3
"""
Turn 46 — 100% Pure-Stdlib Arbitrary-Precision Python `int` Zero-Float Master Verifier
for:
  1. Positive Control of the Unconditional s_7(psi) <= 10 Extension + Bell-Gluing Proof
     on 6 ququarts (s_5 = 7 -> [[5,1,3]]_4 -> Bell-glued [[6,0,4]]_4 = AME(6,4), d_min = 4!)
  2. Code-Theoretic m = 1 r = 2 Exclusion (0/2 valid 6-site codes)
  3. Complete Exhaustive Pure-Int Verification of ALL 22,046/22,046 C_5 m=2 s=11 Codes
     (21,091 EMPTY_COSET + 94 SINGLETON_ANTICOMMUTING + 6 EXACTZ_MACWILLIAMS + 855 EXACTZ_MACWILLIAMS_ARF,
      0 lifts, 0 survivors -> completing 12/12 order-5 s=11 closure with ZERO Statement V!)
  4. 4/4 Negative Tamper Controls

Self-audits its own AST (stdlib only, 0 float literals, 0 true-div '/' ops).
Compatible with Python 3.9.6 and Python 3.14.7.
"""
import ast
import gzip
import json
import os
import sys
import time
from itertools import combinations

ALLOWED_IMPORTS = {"ast", "gzip", "json", "os", "sys", "time", "itertools"}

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

def popcount(x):
    return bin(x).count("1")

def omega4(a, b):
    return (((a >> 0) & (b >> 1)) ^ ((a >> 1) & (b >> 0)) ^
            ((a >> 2) & (b >> 3)) ^ ((a >> 3) & (b >> 2))) & 1

def symp_swap32(v):
    return ((v & 0x55555555) << 1) | ((v & 0xaaaaaaaa) >> 1)

def omega32(a, b):
    return popcount(a & symp_swap32(b)) & 1

def wt_sites(v, nsites):
    w = 0
    for t in range(nsites):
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

def nullspace_basis(rows, nbits):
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

# --- Part 1: Positive Control of s_7 <= 10 Construction on 6 Ququarts (AME(6,4)) ---
def verify_ame64_positive_control():
    """
    Construct the [[5,1,3]]_4 code on 5 ququarts (GF(4) cyclic shifts of (1, w, w, 1, 0)?
    Use the exact additive [[5,1,3]]_4 code = puncture of Hexacode [[6,0,4]]_4!),
    drop 1 generator to get an s_5 = 7 d_min >= 4 code H on sites 0..4,
    execute our EXACT Step 3-6 construction (unique u_B on all 10 pairs B, find x* with
    omega(x*, u_B) = 1, build H' = <H, x*>, Bell-glue H' to site 5), and verify the
    resulting 12-dim code J' on 6 ququarts is totally isotropic with d_min(J') == 4 (AME(6,4))!
    """
    # Exact GF(4) = {0, 1, w=2, w^2=3} multiplication on 2-bit labels:
    # Over F_2, a 1-ququart GF(4)-linear generator (c_0, ..., c_4) gives TWO binary Paulis:
    #   X-type: c_t in {0,1,2,3} mapped to {0, 1, 4, 5} (wait: use Hermitian inner product on GF(4)^6!)
    # Standard Hexacode H_6 over GF(4) = {0,1,w,w^2} (w^2 = w+1):
    # Generators of [6, 3, 4]_4 Hermitian self-dual Hexacode:
    #   g0 = (1, 0, 0, 1, w, w)
    #   g1 = (0, 1, 0, w, 1, w)
    #   g2 = (0, 0, 1, w, w, 1)
    # Check Hermitian inner product <u, v> = sum u_i * v_i^2 = 0:
    #   <g0, g0> = 1 + 1 + w^3 + w^3 = 1 + 1 + 1 + 1 = 0!
    #   <g0, g1> = 0 + 0 + 0 + 1*w^2 + w*1 + w*w^2 = w^2 + w + 1 = 0!
    # Map GF(4) element (a + b*w) on site t to 4-bit Pauli:
    #   Wait: for a 2-qubit site, Pauli X1,Z1,X2,Z2 has 4 bits. Embed GF(4) as 1 -> (X1, Z2), w -> (Z1, X2)?
    #   Simpler! Each codeword c in H_6 gives 2 binary vectors in F_2^{24}:
    #   Let site Pauli be 2-bit X-part (bits 0,2) and 2-bit Z-part (bits 1,3), i.e.
    #   embed a+b*w -> (a, 0, b, 0) for X-copy, and w*(a+b*w) -> ...
    #   Check exact symplectic pairing: map (x, z) in F_2^2 representing x + z*w in GF(4) to
    #   bit0=x, bit1=z (1 qubit? Wait: 1 ququart = 2 qubits = 4 bits, so GF(4)^2 = F_2^4!).
    #   YES! For Hermitian self-dual [6, 3, 4]_4 code C:
    #   Map c = (c_0..c_5) in C to two 12-qubit (6-ququart) Paulis by taking:
    #     For each site t, map GF(4) element alpha -> X-pauli on qubit 1,2 using (alpha) and Z-pauli using (alpha*w)!
    #     Even simpler: a ququart is F_4 x F_4 with symplectic form Tr_{F_4/F_2}(a*d + b*c).
    #     So each c in C gives 4-bit site vector:
    #       c_X: put c_t in (bit0, bit2), 0 in (bit1, bit3)
    #       c_Z: put c_t in (bit1, bit3), 0 in (bit0, bit2)
    #     WAIT: for CSS-like (c_X, c_Z) with C = Hexacode (Hermitian self-dual, NOT Euclidean self-dual!):
    #     <c_X, d_Z> = sum_t (c_t . d_t) = Tr(sum c_t d_t) != 0 for Hexacode!
    #     For Hermitian self-dual C (sum c_t d_t^2 = 0):
    #     The symplectic form on F_4 = {0,1,2,3} (bits x, z) is omega(x+zw, x'+z'w) = x z' + z x' = Tr(u * v^2)!
    #     Check: Tr((x+zw)(x'+z'w^2)) = Tr((x+zw)(x'+z'+z'w)) = (x z' + z x')!
    #     WAIT A SECOND! On 1 ququart = 2 qubits = 4 bits (x0, z0, x1, z1),
    #     we have TWO independent copies of GF(4) with Tr(u v^2), OR we use the standard 4-bit symplectic form:
    #     Map u in GF(4) to 2-bit (x, z) on qubit 0 (bits 0, 1), and v in GF(4) to (x, z) on qubit 1 (bits 2, 3)!
    #     Then omega4((u0, u1), (v0, v1)) = Tr(u0 v0^2 + u1 v1^2)!
    #     So taking C on qubit 0 AND C on qubit 1 gives a 12-dim isotropic code on 6 ququarts (2*6 = 12 gens)
    #     with d_min = 4!!
    gf4_mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    # Hexacode [6,3,4]_4 basis over GF(4):
    hex_g = [
        (1, 0, 0, 1, 2, 2),
        (0, 1, 0, 2, 1, 2),
        (0, 0, 1, 2, 2, 1),
    ]
    # Build 6 binary generators on qubit 0 of each of the 6 sites, and 6 on qubit 1 -> 12 gens of AME(6,4)!
    # Wait: if we just take the 6 gens on qubit 0 and 6 on qubit 1, the 5-site puncture H_8 = H_12 cap F_{0..4}
    # has dim 12 - 4 = 8 (4 on qubit 0, 4 on qubit 1 -> [[5,1,3]]_4)!
    ame6_gens = []
    for q_off in (0, 2):
        for g in hex_g:
            for sc in (1, 2):  # 1 and w give F_2-basis of GF(4)
                v = 0
                for t in range(6):
                    el = gf4_mul[sc][g[t]]
                    v |= el << (4 * t + q_off)
                ame6_gens.append(v)
    assert len(ame6_gens) == 12
    # Check isotropic and d_min == 4 on all 4,096 words
    for a in ame6_gens:
        for b in ame6_gens:
            assert omega32(a, b) == 0
    # Compute H_8 = ame6 cap F_{0..4} (site 5 bits 20..23 == 0):
    # Find kernel of projection to site 5 (4 bits)
    all_ame6 = [0]
    for g in ame6_gens:
        all_ame6 += [x ^ g for x in all_ame6]
    assert all(x == 0 or wt_sites(x, 6) >= 4 for x in all_ame6)
    h8_elems = [x for x in all_ame6 if ((x >> 20) & 0xF) == 0]
    assert len(h8_elems) == 256
    h8_gens = [pv for _, pv in rref_basis(h8_elems)]
    assert len(h8_gens) == 8

    # Drop 1 generator to get an s_5 = 7 d_min >= 4 code H_7 on sites 0..4!
    H7 = h8_gens[:7]
    # Verify unique u_B in H7^perp cap F_B for all 10 2-site subsets B of {0..4}!
    u_B_list = []
    for B in combinations(range(5), 2):
        rows8 = [sum(((symp_swap32(g) >> (4 * si)) & 0xF) << (4 * idx_s)
                     for idx_s, si in enumerate(B)) for g in H7]
        ns8 = nullspace_basis(rows8, 8)
        assert len(ns8) == 1, f"Expected unique u_B on {B}, got {len(ns8)}"
        v20 = sum(((ns8[0] >> (4 * idx_s)) & 0xF) << (4 * si) for idx_s, si in enumerate(B))
        u_B_list.append(v20)
    assert len(u_B_list) == 10

    # Find x* in (H7^perp cap F_{0..4}) \ H7 anticommuting with ALL 10 u_B!
    hp20 = nullspace_basis([symp_swap32(g) & 0xFFFFF for g in H7], 20)
    # Build all elements of H7^perp cap F_{0..4} mod H7 (64 classes -> 3 logical qubits!)
    h_pivs = rref_basis(H7)
    q_pivs = list(h_pivs); q_gens = []
    for v in hp20:
        w = v
        for pb, pv in q_pivs:
            if (w >> pb) & 1: w ^= pv
        if w:
            pb = w.bit_length() - 1
            q_pivs = [(b, (p ^ w) if ((p >> pb) & 1) else p) for b, p in q_pivs]
            q_pivs.append((pb, w)); q_pivs.sort(reverse=True); q_gens.append(v)
    assert len(q_gens) == 6
    q_all = [0]
    for qg in q_gens: q_all += [x ^ qg for x in q_all]
    x_stars = [x for x in q_all[1:] if all(omega32(x, uB) == 1 for uB in u_B_list)]
    assert len(x_stars) >= 1
    x_star = x_stars[0]

    # Step 5: Extend H' = <H7, x*> (dim 8 on 5 sites) and verify d_min(H') == 4 & d_min(H'^perp) == 3!
    Hp = H7 + [x_star]
    for a in Hp:
        for b in Hp: assert omega32(a, b) == 0
    hp_el = [0]
    for g in Hp: hp_el += [x ^ g for x in hp_el]
    assert len(hp_el) == 256 and min(wt_sites(x, 5) for x in hp_el[1:]) == 4
    hp_dual_basis = nullspace_basis([symp_swap32(g) & 0xFFFFF for g in Hp], 20)
    assert len(hp_dual_basis) == 12
    hp_dual_el = [0]
    for g in hp_dual_basis: hp_dual_el += [x ^ g for x in hp_dual_el]
    assert min(wt_sites(x, 5) for x in hp_dual_el[1:]) == 3

    # Step 6: Bell-glue H' to site 5 via symplectic basis (X1', Z1', X2', Z2') of H'^perp / H'!
    hp_pivs = rref_basis(Hp)
    rem = []
    q2_pivs = list(hp_pivs)
    for v in hp_dual_basis:
        w = v
        for pb, pv in q2_pivs:
            if (w >> pb) & 1: w ^= pv
        if w:
            pb = w.bit_length() - 1
            q2_pivs = [(b, (p ^ w) if ((p >> pb) & 1) else p) for b, p in q2_pivs]
            q2_pivs.append((pb, w)); q2_pivs.sort(reverse=True); rem.append(v)
    assert len(rem) == 4
    sbasis4 = []
    while rem:
        u = rem.pop(0)
        vi = next(i for i, w in enumerate(rem) if omega32(u, w) == 1)
        v = rem.pop(vi)
        sbasis4.extend([u, v])
        rem = [w ^ (u if omega32(w, v) else 0) ^ (v if omega32(w, u) else 0) for w in rem]
    # Glue sbasis4[k] with (1 << (20 + k)) for k = 0..3 -> 12-dim code J' on 6 ququarts!
    Jp = Hp + [sbasis4[k] | (1 << (20 + k)) for k in range(4)]
    assert len(Jp) == 12
    for a in Jp:
        for b in Jp: assert omega32(a, b) == 0
    jp_el = [0]
    for g in Jp: jp_el += [x ^ g for x in jp_el]
    assert len(jp_el) == 4096 and min(wt_sites(x, 6) for x in jp_el[1:]) == 4
    return {"ame64_s5_7_unique_uB": 10, "ame64_x_stars_found": len(x_stars),
            "ame64_Hp_dmin": 4, "ame64_Hp_dual_dmin": 3, "ame64_Jp_dim": 12, "ame64_Jp_dmin": 4,
            "Jp_gens": Jp}

# --- Pure-int n=5 (N=1024) symplectic FWHT ---
SWAP10 = [((i & 0x155) << 1) | ((i & 0x2aa) >> 1) for i in range(1024)]
Y_EVEN10 = []
ALPHA10 = []
for _i in range(1024):
    _yc = 0
    for _k in range(5):
        if ((_i >> (2 * _k)) & 1) and ((_i >> (2 * _k + 1)) & 1):
            _yc += 1
    _ev = ((_yc & 1) == 0)
    Y_EVEN10.append(_ev)
    ALPHA10.append(1 if _ev else -1)
assert sum(1 for e in Y_EVEN10 if e) == 528

def symp_fwht_pureint10(vec):
    a = [vec[SWAP10[i]] for i in range(1024)]
    h = 1
    while h < 1024:
        step = h << 1
        for base in range(0, 1024, step):
            for j in range(base, base + h):
                x = a[j]; y = a[j + h]
                a[j] = x + y; a[j + h] = x - y
        h = step
    return a

CUTS_70 = list(combinations(range(8), 4))
def rot5_cut(A):
    return tuple(sorted(((s + 1) % 5) if s < 5 else s for s in A))
_sc = set(); CUTS_14 = []
for _A in CUTS_70:
    if _A in _sc: continue
    CUTS_14.append(_A)
    _cur = _A
    for _ in range(5): _sc.add(_cur); _cur = rot5_cut(_cur)
assert len(CUTS_14) == 14

def has_empty_coset_s11(gens11):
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
    assert len(q_gens) == 10
    q_swaps = [symp_swap32(q) for q in q_gens]
    def to_q(x):
        c = 0
        for i, qs in enumerate(q_swaps):
            if popcount(x & qs) & 1: c |= 1 << i
        return c
    cov = bytearray(1024); L_cuts14 = []
    for A in CUTS_70:
        rows16 = [sum(((symp_swap32(g) >> (4 * si)) & 0xF) << (4 * idx_s)
                      for idx_s, si in enumerate(A)) for g in gens11]
        ns16 = nullspace_basis(rows16, 16)
        assert len(ns16) == 5
        lb = [to_q(sum(((v16 >> (4 * idx_s)) & 0xF) << (4 * si)
                       for idx_s, si in enumerate(A))) for v16 in ns16]
        span = [0]
        for b in lb: span += [x ^ b for x in span]
        for x in span:
            if x: cov[x] = 1
        if A in CUTS_14: L_cuts14.append((A, lb))
    W = [x for x in range(1, 1024) if not cov[x]]
    for A, lb in L_cuts14:
        fn = nullspace_basis(lb, 10)
        cnt = [0] * 32
        for w in W:
            cos = 0
            for i, f in enumerate(fn):
                if popcount(w & f) & 1: cos |= 1 << i
            cnt[cos] += 1
        if min(cnt[1:]) == 0:
            return True
    return False

def verify_singleton_anticomm(rec):
    gens11 = rec["gens11"]
    q1_32 = rec["q1_32"]; q2_32 = rec["q2_32"]
    A1 = tuple(rec["cut_A1"]); A2 = tuple(rec["cut_A2"])
    assert omega32(q1_32, q2_32) == 1, "Singleton pair does not anticommute!"
    assert all(omega32(q1_32, g) == 0 for g in gens11)
    assert all(omega32(q2_32, g) == 0 for g in gens11)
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
    def to_q(x):
        c = 0
        for i, qs in enumerate(q_swaps):
            if popcount(x & qs) & 1: c |= 1 << i
        return c
    cov = bytearray(1024); cut_map = {}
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
        cut_map[tuple(A)] = span
    assert sum(cov) == rec["ncov"]
    for A, q32 in [(A1, q1_32), (A2, q2_32)]:
        qq = to_q(q32)
        sp = cut_map[A]
        assert qq not in set(sp)
        uncov = [qq ^ l for l in sp if not cov[qq ^ l]]
        assert uncov == [qq], f"Coset not singleton: {len(uncov)}"

def verify_exactz_n5_cert(rec):
    gens11 = rec["gens11"]
    sbasis = rec["sbasis"]
    assert len(gens11) == 11 and len(sbasis) == 10
    for v in sbasis:
        assert all(omega32(v, g) == 0 for g in gens11)
    for i in range(10):
        for j in range(10):
            assert omega32(sbasis[i], sbasis[j]) == (1 if (i ^ j) == 1 else 0)
    swaps_inter = []
    for i in range(5):
        swaps_inter.append(symp_swap32(sbasis[2 * i + 1]))
        swaps_inter.append(symp_swap32(sbasis[2 * i]))
    def to_q(x):
        c = 0
        for i, qs in enumerate(swaps_inter):
            if popcount(x & qs) & 1: c |= 1 << i
        return c
    cov = bytearray(1024)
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
    assert sum(cov) == rec["ncov"]

    u = [0] * 1024
    for idx, val in rec["u_sparse"]:
        assert isinstance(idx, int) and isinstance(val, int)
        u[idx] = val
    y = [0] * 1024
    for idx, val in rec["y_sparse"]:
        assert isinstance(idx, int) and isinstance(val, int)
        y[idx] = val

    if rec["verdict"] == "EXACTZ_MACWILLIAMS":
        assert len(rec["y_sparse"]) == 0
        Fu = symp_fwht_pureint10(u)
        g = [Fu[a] - 32 * u[a] for a in range(1024)]
    elif rec["verdict"] == "EXACTZ_MACWILLIAMS_ARF":
        for a in range(1024):
            if Y_EVEN10[a]:
                assert y[a] >= 0, f"Negative y on even-Y {a}: {y[a]}"
        Fu = symp_fwht_pureint10(u)
        Fy = symp_fwht_pureint10(y)
        g = [(Fu[a] - 32 * u[a]) - ALPHA10[a] * Fy[a] for a in range(1024)]
    else:
        raise ValueError(f"Unknown verdict {rec['verdict']}")
    assert g[0] > 0, f"g[0] = {g[0]} <= 0"
    mgW = min(g[a] for a in range(1, 1024) if not cov[a])
    assert mgW >= 0, f"min_gW = {mgW} < 0"
    assert g[0] == rec["g0"] and mgW == rec["min_gW"]
    return g[0], mgW

def main():
    t0 = time.time()
    self_path = os.path.abspath(__file__)
    ast_info = audit_self_ast(self_path)
    base_dir = os.path.dirname(self_path)

    # Part 1: Positive Control on AME(6,4)
    pc = verify_ame64_positive_control()

    # Part 2: Re-enumerate C_5 m=2 from scratch (Sp(4,2), PG(3,16), m=1 A1==0, 130 A2 + 776 B = 906 H_4, 22,046 s=11)
    def poly_mul5(a, b):
        res = 0
        for i in range(5):
            if (a >> i) & 1:
                for j in range(5):
                    if (b >> j) & 1: res ^= 1 << ((i + j) % 5)
        return res
    def poly_recip5(p):
        r = 0
        for i in range(5):
            if (p >> i) & 1: r ^= 1 << ((5 - i) % 5)
        return r

    e4 = 0b11110
    V4_el = [0] * 16
    for c in range(16):
        v = 0
        for k in range(4):
            if (c >> k) & 1: v ^= poly_mul5(1 << k, e4)
        V4_el[c] = v
    f16_from_poly = {v: i for i, v in enumerate(V4_el)}
    mul16 = [[f16_from_poly[poly_mul5(V4_el[i], V4_el[j])] for j in range(16)] for i in range(16)]
    one16 = f16_from_poly[e4]
    inv16 = [0] * 16
    for a in range(1, 16):
        for b in range(1, 16):
            if mul16[a][b] == one16: inv16[a] = b
    conj16 = [f16_from_poly[poly_recip5(V4_el[a])] for a in range(16)]
    norm16 = [mul16[a][conj16[a]] for a in range(16)]
    e4_pow = [f16_from_poly[poly_mul5(1 << k, e4)] for k in range(4)]

    c5 = (2, 5, 10, 14)
    def apply_sp4_vec(g, v):
        out = 0
        for i in range(4):
            if (v >> i) & 1: out ^= g[i]
        return out
    c5_pows = [1]
    for _ in range(4): c5_pows.append(apply_sp4_vec(c5, c5_pows[-1]))
    phi_raw = [0] * 16
    for a in range(16):
        v = 0
        for k in range(4):
            if (a >> k) & 1: v ^= c5_pows[k]
        phi_raw[a] = v
    s_scale = next(x for x in range(1, 16) if mul16[norm16[x]][13] == one16)
    phi = [phi_raw[mul16[s_scale][a]] for a in range(16)]

    def vec6_to_int(u, a5, a6):
        res = (phi[a5] << 20) | (phi[a6] << 24)
        for j in range(4):
            m = V4_el[u[j]]
            for t in range(5):
                if (m >> t) & 1: res |= 1 << (4 * t + j)
        return res
    def v1_5_to_int(c, d):
        res = d << 28
        for t in range(5): res |= c << (4 * t)
        return res
    def herm4_pair(u, v):
        return (mul16[u[0]][conj16[v[1]]] ^ mul16[u[1]][conj16[v[0]]] ^
                mul16[u[2]][conj16[v[3]]] ^ mul16[u[3]][conj16[v[2]]])
    def herm4(u): return herm4_pair(u, u)
    def wt04(t): return popcount(V4_el[t[0]] | V4_el[t[1]] | V4_el[t[2]] | V4_el[t[3]])
    def min_wt04(t):
        if t == (0, 0, 0, 0): return 0
        return min(wt04((mul16[c][t[0]], mul16[c][t[1]], mul16[c][t[2]], mul16[c][t[3]])) for c in range(1, 16))
    def norm_f16_4(t):
        for x in t:
            if x:
                ix = inv16[x]
                return tuple(mul16[ix][y] for y in t)
        return t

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
                    if (gi >> j) & 1: out[j] ^= ti
        return tuple(out)

    lines4 = [t for a in range(16) for b in range(16) for c in range(16) for d in range(16)
              for t in [(a, b, c, d)] if t != (0, 0, 0, 0) and norm_f16_4(t) == t]
    assert len(lines4) == 4369
    seen = set(); orbs4 = []
    for t in lines4:
        if t in seen: continue
        orb = {norm_f16_4(apply_sp4_f16(g, t)) for g in sp4}
        seen |= orb; orbs4.append((t, len(orb), min_wt04(t), herm4(t)))
    assert len(orbs4) == 18 and sum(x[1] for x in orbs4) == 4369

    norm_reps = {}
    for x in range(1, 16):
        if norm16[x] not in norm_reps: norm_reps[norm16[x]] = x

    H1_dim3 = []
    for r in range(1, 16):
        perp_r = [x for x in range(1, 16) if omega4(x, r) == 0 and x != r]
        a = perp_r[0]; b = next(x for x in perp_r if omega4(a, x) == 1)
        H1_dim3.append([v1_5_to_int(r, 0), v1_5_to_int(a, 1), v1_5_to_int(b, 2)])
        H1_dim3.append([v1_5_to_int(r, 4), v1_5_to_int(a, 1), v1_5_to_int(b, 2)])

    H4_A2 = []; valid_A1 = 0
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
            mw_cos = min(min_wt04((w[0] ^ cu[0], w[1] ^ cu[1], w[2] ^ cu[2], w[3] ^ cu[3])) for cu in u_span)
            if hw == one16 and mw_cos >= 4: valid_A1 += 1
            nb = one16 ^ hw
            if nb != 0 and mw_cos >= 3: valid_w.append((w, norm_reps[nb]))
        cseen = set()
        for w, b6 in valid_w:
            coset = frozenset(tuple(w[j] ^ cu[j] for j in range(4)) for cu in u_span)
            if coset in cseen: continue
            for g in stab_u:
                gw = apply_sp4_f16(g, w)
                cseen.add(frozenset(tuple(gw[j] ^ cu[j] for j in range(4)) for cu in u_span))
            gens8 = [vec6_to_int(tuple(mul16[p][u[j]] for j in range(4)), 0, 0) for p in e4_pow] + \
                    [vec6_to_int(tuple(mul16[p][w[j]] for j in range(4)), p, mul16[p][b6]) for p in e4_pow]
            H4_A2.append(("A2", len(H4_A2), gens8))
    assert valid_A1 == 0 and len(H4_A2) == 130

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
            for g in stab_u: wseen.add(norm_f16_4(apply_sp4_f16(g, tw)))
            gens8 = [vec6_to_int(tuple(mul16[p][u[j]] for j in range(4)), p, 0) for p in e4_pow] + \
                    [vec6_to_int(tuple(mul16[p][w[j]] for j in range(4)), 0, p) for p in e4_pow]
            H4_B.append(("B", len(H4_B), gens8))
    assert len(H4_B) == 776

    # Load all 955 non-empty certificates indexed by (kind, h4_idx, h1_idx)
    with gzip.open(os.path.join(base_dir, "c5_m2_s11_all955_exactz_certs.json.gz"), "rt", encoding="utf-8") as f:
        cert_data = json.load(f)
    cert_map = {(c["kind"], c["h4_idx"], c["h1_idx"]): c for c in cert_data["certs"]}
    assert len(cert_map) == 955

    # Part 3: Verify ALL 22,046/22,046 valid C_5 m=2 s=11 codes!
    n_valid_A2 = 0; n_valid_B = 0
    n_empty = 0; n_anti = 0; n_mw = 0; n_arf = 0
    min_g0 = 10**18; min_gW_all = 10**18

    for kind, h4_idx, gens8 in H4_A2 + H4_B:
        # Check isotropy of gens8
        for a in gens8:
            for b in gens8: assert omega32(a, b) == 0
        e8 = [0]
        for g in gens8: e8 += [x ^ g for x in e8]
        ok_d0 = {c: min(wt_sites(v1_5_to_int(c, 0) ^ e, 8) for e in e8) >= 5 for c in range(1, 16)}
        ok_d1 = {c: min(wt_sites(v1_5_to_int(c, 0) ^ e, 8) for e in e8) >= 4 for c in range(1, 16)}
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
            if kind == "A2": n_valid_A2 += 1
            else: n_valid_B += 1
            gens11 = gens8 + h1
            key = (kind, h4_idx, h1_idx)
            if key in cert_map:
                rec = cert_map[key]
                assert rec["gens11"] == gens11
                if rec["verdict"] == "SINGLETON_ANTICOMMUTING":
                    verify_singleton_anticomm(rec)
                    n_anti += 1
                else:
                    g0, mgW = verify_exactz_n5_cert(rec)
                    if g0 < min_g0: min_g0 = g0
                    if mgW < min_gW_all: min_gW_all = mgW
                    if rec["verdict"] == "EXACTZ_MACWILLIAMS": n_mw += 1
                    else: n_arf += 1
            else:
                assert has_empty_coset_s11(gens11), f"Code {key} has neither cert nor empty coset!"
                n_empty += 1

    assert n_valid_A2 == 1950 and n_valid_B == 20096
    assert n_empty == 21091 and n_anti == 94 and n_mw == 6 and n_arf == 855
    assert n_empty + n_anti + n_mw + n_arf == 22046

    # Part 4: 4/4 Negative Tamper Controls
    tampers = {}
    # Tamper 1: Corrupt Bell-glued AME(6,4) code by flipping 1 bit on generator 0 -> breaks isotropy or d_min=4
    bad_jp = list(pc["Jp_gens"])
    bad_jp[0] ^= 1
    iso_ok = all(omega32(a, b) == 0 for a in bad_jp for b in bad_jp)
    tampers["tamper1_ame64_glued_corrupt_rejected"] = (not iso_ok)
    assert not iso_ok

    # Tamper 2: Corrupt anticommuting singleton witness (q2 = q1)
    anti_rec = next(c for c in cert_data["certs"] if c["verdict"] == "SINGLETON_ANTICOMMUTING")
    bad2 = dict(anti_rec, q2_32=anti_rec["q1_32"])
    try:
        verify_singleton_anticomm(bad2)
        raise RuntimeError("Tamper 2 NOT rejected!")
    except AssertionError:
        tampers["tamper2_anticomm_pair_rejected"] = True

    # Tamper 3: Corrupt pure MacWilliams cert (perturb u[0])
    mw_rec = next(c for c in cert_data["certs"] if c["verdict"] == "EXACTZ_MACWILLIAMS")
    bad3 = dict(mw_rec)
    bad3["u_sparse"] = [[i, (v + 100000 if i == 0 else v)] for i, v in mw_rec["u_sparse"]]
    try:
        verify_exactz_n5_cert(bad3)
        raise RuntimeError("Tamper 3 NOT rejected!")
    except AssertionError:
        tampers["tamper3_macwilliams_cert_rejected"] = True

    # Tamper 4: Corrupt MacWilliams+Arf cert (set even-Y y[0] = -1)
    arf_rec = next(c for c in cert_data["certs"] if c["verdict"] == "EXACTZ_MACWILLIAMS_ARF")
    bad4 = dict(arf_rec)
    bad4["y_sparse"] = [[0, -1]] + [[i, v] for i, v in arf_rec["y_sparse"] if i != 0]
    try:
        verify_exactz_n5_cert(bad4)
        raise RuntimeError("Tamper 4 NOT rejected!")
    except AssertionError:
        tampers["tamper4_arf_evenY_neg_rejected"] = True

    elapsed_ms = int((time.time() - t0) * 1000)
    receipt = {
        "status": "ALL_TURN46_ZEROFLOAT_CHECKS_PASSED",
        "ast_audit": ast_info,
        "ame64_positive_control": {k: v for k, v in pc.items() if k != "Jp_gens"},
        "sp4_order": 720,
        "pg3_16_lines": 4369,
        "pg3_16_sp4_orbits": 18,
        "c5_m1_valid_6site_r2": valid_A1,
        "c5_m2_h4_A2_orbits": len(H4_A2),
        "c5_m2_h4_B_orbits": len(H4_B),
        "c5_m2_valid_s11_A2": n_valid_A2,
        "c5_m2_valid_s11_B": n_valid_B,
        "c5_m2_valid_s11_total": 22046,
        "c5_m2_verified_empty_coset": n_empty,
        "c5_m2_verified_singleton_anticommuting": n_anti,
        "c5_m2_verified_exactz_macwilliams": n_mw,
        "c5_m2_verified_exactz_macwilliams_arf": n_arf,
        "c5_m2_lifts": 0,
        "c5_m2_survivors": 0,
        "c5_m2_min_g0": min_g0,
        "c5_m2_min_gW": min_gW_all,
        "tamper_controls": tampers,
        "tamper_controls_passed": 4,
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))
    print(f"# elapsed_ms={elapsed_ms} python={sys.version.split()[0]}", file=sys.stderr)

if __name__ == "__main__":
    main()
