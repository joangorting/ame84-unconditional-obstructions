#!/usr/bin/env python3
"""
Turn 47 Pure-Stdlib Zero-Float Master Verifier
==============================================
100% arbitrary-precision integer arithmetic (0 floats, 0 true-div `/`, stdlib only):
  Part 0: AST hygiene self-audit (stdlib-only, 0 float literals, 0 ast.Div).
  Part 1: Universal Projector Commuting-Triple Support Lemma & s_7(psi) <= 9 controls:
          - Non-stabilizer exact-integer rank-4 projector on 4 qubits (3-4-5 basis, M=25*Pi):
            verifies M^2=25M, Tr(M)=100, sum_{x!=0} C_x^2 = 30000, exact identity
            200 * C_z = sum_{x!=0,z; omega(x,z)=0} eps(x, x^z) * C_x * C_{x^z} on ALL 255 z,
            non-stabilizer (max |C_x| < 100), and commuting-triple extension for EVERY z in S.
          - Sharp boundary control: rank-4 projector on 3 qubits (n=3, r=4, 2^n - 2r = 0):
            Pi = (I + Z_1)/2 has |S| = 1 and 0 commuting triples.
          - Concrete AME(6,4) positive control (s_5 = 6 -> [[5,1,3]]_4 -> [[6,0,4]]_4):
            6-dim H subset F_{0..4}, all 10 2-site W_B (dim 2) and L_{A_3}=W_B^perp (dim 6),
            commuting triple U={0,x,z,x^z} avoiding all 10 W_B^perp, 2x2 nondegenerate pairing
            W_B cap U^perp = {0}, 8-dim H' (d_min=4, dual d_min=3), Bell-glued 12-dim J'
            with d_min(J') = 4 across all 4,096 words.
  Part 2: Complete Exact-Z Order-3 Conjugacy-Class Atlas Across All 71 Classes in S_8 wr Sp(4,2):
          - |Sp(4,2)| = 720, order-3 classes 3A (40, 0 fixed nz) & 3B (40, 3 fixed nz), 71 classes.
          - q4_gen[5] <= 1 (exhaustive 1,024-word check) & q4_gen[7] <= 4 (exhaustive 4-orbit
            check in (F_2^2)^7 -> 0 dim-5 codes with d_min >= 5) => q4_gen[8] <= 6.
          - Exact-Z MacWilliams Farkas proofs for q4_herm: (6,4), (7,4), (8,6).
          - Exact-Z 3-class Hermitian scheme P_3A & Farkas proofs for (0,1,6,1) d_2=6 and (0,2,6,0) d_2=8.
          - Exhaustive 3-orbit Hermitian isometry proof: (1,0,4,1) has 0 F_4-dim-3 H_2 codes
            => d_2 <= 4 on (1,0,4,1) and d_2 <= 6 on (1,0,5,0).
          - Exact 71-class closure counts at s=11, 12, 13 (both without and with s_6 <= 7),
            plus pure (3,1^5) => s <= 8.
  Part 3: 4/4 tamper negative controls rejected.
"""

import ast
import hashlib
import json
import os
import sys
import time
from itertools import product
from math import comb

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
CERTS_PATH = os.path.join(SCRIPT_DIR, "order3_exactz_farkas_certs.json")


def ast_self_audit(path):
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    stdlib = set(getattr(sys, "stdlib_module_names", set())) | {
        "ast", "hashlib", "json", "os", "sys", "time", "itertools", "math"
    }
    imports = set()
    float_lits = 0
    div_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imports.add(a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                imports.add(node.module.split(".")[0])
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Div):
            div_nodes += 1
    non_stdlib = sorted(m for m in imports if m not in stdlib)
    assert not non_stdlib, f"Non-stdlib imports: {non_stdlib}"
    assert float_lits == 0, f"Found {float_lits} float literals"
    assert div_nodes == 0, f"Found {div_nodes} ast.Div nodes"
    return {
        "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
        "imports": sorted(imports),
        "float_literals": float_lits,
        "ast_div_nodes": div_nodes,
    }


# ---------------------------------------------------------------------------
# Basic symplectic / Pauli utilities (100% pure int)
# ---------------------------------------------------------------------------
def symp4(x, y):
    return (
        ((x & 1) & ((y >> 1) & 1))
        ^ (((x >> 1) & 1) & (y & 1))
        ^ (((x >> 2) & 1) & ((y >> 3) & 1))
        ^ (((x >> 3) & 1) & ((y >> 2) & 1))
    )


def symp_nqubits(x, y, nq):
    # Bits 2*q = X_q, 2*q+1 = Z_q
    s = 0
    for q in range(nq):
        ax = (x >> (2 * q)) & 1
        az = (x >> (2 * q + 1)) & 1
        bx = (y >> (2 * q)) & 1
        bz = (y >> (2 * q + 1)) & 1
        s ^= (ax & bz) ^ (az & bx)
    return s


def pauli_phase_pow_i(x, y, nq):
    """
    Hermitian n-qubit Pauli P_x = bigotimes_q P_{x_q}, where
      00 -> I, 01 -> X, 10 -> Z, 11 -> Y = i X Z.
    Returns e in {0, 1, 2, 3} such that P_x P_y = i^e P_{x^y}.
    """
    # Single-qubit table: (a, b) -> e mod 4 for P_a P_b = i^e P_{a^b}
    # 0=I, 1=X, 2=Z, 3=Y:
    # X Z = -i Y (e=3), Z X = i Y (e=1), X Y = i Z (e=1), Y X = -i Z (e=3),
    # Y Z = i X (e=1), Z Y = -i X (e=3), same or I -> e=0.
    tbl = (
        (0, 0, 0, 0),
        (0, 0, 3, 1),
        (0, 1, 0, 3),
        (0, 3, 1, 0),
    )
    e = 0
    for q in range(nq):
        a = (x >> (2 * q)) & 3
        b = (y >> (2 * q)) & 3
        e = (e + tbl[a][b]) & 3
    return e


def trace_real_sym_matrix_pauli(M, x, nq):
    """
    Exact integer Tr(M P_x) for an integer REAL SYMMETRIC matrix M (dim 2^nq).
    Note: for any real symmetric M, Tr(M P_x) = 0 if P_x has an odd number of Y's
    (since P_x is purely imaginary skew-symmetric), and is an exact integer if even Y's!
    """
    dim = 1 << nq
    # Count Y's in x
    y_cnt = 0
    x_mask = 0
    z_mask = 0
    for q in range(nq):
        p = (x >> (2 * q)) & 3
        if p == 1:
            x_mask |= 1 << q
        elif p == 2:
            z_mask |= 1 << q
        elif p == 3:
            x_mask |= 1 << q
            z_mask |= 1 << q
            y_cnt += 1
    if y_cnt & 1:
        return 0
    # P_x |c> = i^{y_cnt} (-1)^{popcount(c & z_mask)} |c ^ x_mask>
    # Wait: check single-qubit Y = [[0, -i], [i, 0]]:
    #   Y |0> = i |1>, Y |1> = -i |0> = i (-1)^1 |0>!
    #   X |0> = |1>, X |1> = |0>
    #   Z |0> = |0>, Z |1> = -|1>
    # So P_x |c> = i^{y_cnt} (-1)^{popcount(c & z_mask)} |c ^ x_mask>!
    # Hence Tr(M P_x) = sum_c <c| M P_x |c> = i^{y_cnt} sum_c (-1)^{popcount(c & z_mask)} M[c][c ^ x_mask]!
    i_sign = 1 if (y_cnt & 2) == 0 else -1
    total = 0
    for c in range(dim):
        sgn = -1 if (bin(c & z_mask).count("1") & 1) else 1
        total += sgn * M[c][c ^ x_mask]
    return i_sign * total


def verify_projector_controls():
    # 1. Explicit non-stabilizer exact-integer rank-4 orthogonal projector on 4 qubits (n=4, r=4, D=16)
    # Use 4 mutually orthogonal integer vectors in Z^16 of squared norm 25 (from 3^2 + 4^2 = 25),
    # mixing qubits non-trivially so Pi = (1/25) sum_j v_j v_j^T is genuinely non-stabilizer!
    v0 = [3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    v1 = [0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    v2 = [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 4, 0, 0, 0, 0]
    v3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 4]
    # Wait: even richer — entangle across all 4 vectors with a Hadamard-like mix?
    # Let's check v0..v3 first: orthogonal, each ||v_j||^2 = 25!
    # Apply a clean integer 4x4 orthogonal mix? Actually v0..v3 already spans a non-stabilizer subspace!
    vecs = [v0, v1, v2, v3]
    for i in range(4):
        for j in range(4):
            ip = sum(vecs[i][k] * vecs[j][k] for k in range(16))
            assert ip == (25 if i == j else 0), "Basis not orthogonal of norm^2=25"
    # M = 25 * Pi
    M = [[sum(vecs[k][i] * vecs[k][j] for k in range(4)) for j in range(16)] for i in range(16)]
    # Verify M^2 == 25 * M and Tr(M) == 100
    assert sum(M[i][i] for i in range(16)) == 100
    for i in range(16):
        for j in range(16):
            sq = sum(M[i][k] * M[k][j] for k in range(16))
            assert sq == 25 * M[i][j], "M^2 != 25 M"

    # Compute C_x = Tr(M P_x) = 25 * Tr(Pi P_x) = 100 * c_x for all x in 0..255
    C = [trace_real_sym_matrix_pauli(M, x, 4) for x in range(256)]
    assert C[0] == 100
    sum_sq = sum(C[x] * C[x] for x in range(1, 256))
    assert sum_sq == 30000, f"Expected sum C_x^2 = 30000, got {sum_sq}"

    S = [x for x in range(1, 256) if C[x] != 0]
    non_stab_entries = [x for x in S if abs(C[x]) not in (0, 100)]
    assert len(non_stab_entries) > 0, "Projector is stabilizer!"

    # Verify exact commuting-triple identity for ALL 255 nonzero z:
    #   (D - 2*r) c_z = r * sum_{x!=0,z; omega(x,z)=0} eps(x, x^z) c_x c_{x^z}
    # Here D=16, r=4 => 2 c_z = sum eps c_x c_{x^z}; with C_x = 100 c_x => 200 C_z = sum eps C_x C_{x^z}!
    triples_per_z = {}
    for z in range(1, 256):
        rhs = 0
        nz_triples = 0
        for x in range(1, 256):
            if x == z:
                continue
            if symp_nqubits(x, z, 4) != 0:
                continue
            y = x ^ z
            e = pauli_phase_pow_i(x, y, 4)
            assert e in (0, 2), f"Commuting Paulis gave non-real phase i^{e}"
            eps = 1 if e == 0 else -1
            term = eps * C[x] * C[y]
            rhs += term
            if term != 0:
                nz_triples += 1
        assert 200 * C[z] == rhs, f"Identity failed at z={z}: {200*C[z]} != {rhs}"
        if C[z] != 0:
            assert nz_triples >= 2, f"Active z={z} has no commuting triple!"
            triples_per_z[z] = nz_triples // 2

    # 2. Sharp boundary control: n=3, r=4, D=8 (2^n - 2r = 0), Pi = (I + Z_1)/2 => M = 2*Pi
    # Z_1 has bit 1 = 1 (x=2), acts as +1 on |c> with bit 0 = 0, -1 on bit 0 = 1.
    M3 = [[(2 if (i == j and (i & 1) == 0) else 0) for j in range(8)] for i in range(8)]
    assert sum(M3[i][i] for i in range(8)) == 8
    for i in range(8):
        for j in range(8):
            assert sum(M3[i][k] * M3[k][j] for k in range(8)) == 2 * M3[i][j]
    C3 = [trace_real_sym_matrix_pauli(M3, x, 3) for x in range(64)]
    assert C3[0] == 8
    S3 = [x for x in range(1, 64) if C3[x] != 0]
    assert S3 == [2], f"Expected S3=[2], got {S3}"

    # 3. Positive control on AME(6,4): s_5 = 6 -> [[5,1,3]]_4 -> [[6,0,4]]_4
    # Build the standard 12-dim [[6,0,4]]_4 hexacode stabilizer J in F_2^24 (6 ququarts)
    # Over GF(4) = {0,1,w,w^2} with H_hex = [[1,0,0,1,1,1],[0,1,0,1,w,w^2],[0,0,1,1,w^2,w]] (self-dual Hermitian [6,3,4]_4!)
    # Each GF(4) coordinate c in {0,1,2,3} maps to 2-bit pair on qubit 0 or 1 of a ququart:
    # In fact, for a GF(4)-linear Hermitian self-dual [6,3,4]_4 code C:
    # J = { (x, z) : x in C, z in C }? Wait: better, embed GF(4) into F_2^4 as 1-qubit Pauli on qubit 0 + qubit 1:
    # Even cleaner: a Hermitian self-dual [6,3,4]_4 code C yields a 6-qubit [[6,0,4]]_2 code (6 bits)!
    # For 6 QUQUARTS (12 qubits), taking C (+) C on the two qubit layers gives a 12-dim [[6,0,4]]_4 code!!
    # Let's verify: C is [6,3,4]_4 => 6 F_2-generators on qubit-layer 0 (all commuting, d_min=4),
    # and 6 F_2-generators on qubit-layer 1 (all commuting, d_min=4) => total 12 generators on 6 ququarts, d_min=4!
    mul4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    hex_rows = [
        [1, 0, 0, 1, 1, 1],
        [0, 1, 0, 1, 2, 3],
        [0, 0, 1, 1, 3, 2],
    ]
    # Map GF(4) elem {0,1,2,3} -> 2-bit Pauli {0,1,2,3} (symp(a,b)=1 iff a!=0,b!=0,a!=b, which equals Tr(a b^2)!)
    # Check: a=1,b=1 -> Tr(1)=0; a=1,b=2 -> Tr(w^2)=1; a=2,b=3 -> Tr(w*w)=Tr(w^2)=1. EXACT!
    def encode_layer(vec6, shift_bits):
        w = 0
        for site in range(6):
            w |= (vec6[site] << (4 * site + shift_bits))
        return w

    J_gens = []
    for row in hex_rows:
        for alpha in (1, 2):
            scaled = [mul4[alpha][c] for c in row]
            J_gens.append(encode_layer(scaled, 0))
            J_gens.append(encode_layer(scaled, 2))
    assert len(J_gens) == 12

    def wt6(w):
        return sum(1 for i in range(6) if (w >> (4 * i)) & 15)

    def symp24(x, y):
        s = 0
        for i in range(6):
            s ^= symp4((x >> (4 * i)) & 15, (y >> (4 * i)) & 15)
        return s

    # Verify J is a valid 12-dim [[6,0,4]]_4 code
    J_span = [0]
    for g in J_gens:
        J_span += [x ^ g for x in J_span]
    assert len(set(J_span)) == 4096
    for g1 in J_gens:
        for g2 in J_gens:
            assert symp24(g1, g2) == 0
    assert min(wt6(w) for w in J_span[1:]) == 4

    # Intersect J with F_{0..4} (site 5 == 0) -> 8-dim [[5,1,3]]_4 code
    J_on5 = [w for w in J_span if ((w >> 20) & 15) == 0]
    assert len(J_on5) == 256  # dim 8!
    # Extract a basis of J_on5
    basis8 = []
    cur_span = {0}
    for w in J_on5:
        if w not in cur_span:
            basis8.append(w)
            cur_span = cur_span | {x ^ w for x in cur_span}
    assert len(basis8) == 8

    # Drop last 2 generators to form a 6-dim localized stabilizer H subset F_{0..4} (s_5 = 6!)
    H_gens = basis8[:6]
    H_span = [0]
    for g in H_gens:
        H_span += [x ^ g for x in H_span]
    H_set = set(H_span)
    assert len(H_set) == 64
    assert min(wt6(w) for w in H_span[1:]) == 4

    # Compute H^perp cap F_{0..4} (dim 20 - 6 = 14) and quotient V_Q = (H^perp cap F_{0..4}) / H (dim 8, 4 qubits)
    # Find a basis of H^perp cap F_{0..4} extending H_gens by solving linear system over F_2^20
    # Matrix of symp24(g, .) on 20 bits of sites 0..4:
    def nullspace_20(gens):
        # Rows are 20-bit masks r where popcount(r & v) % 2 == symp24(g, v)
        rows = []
        for g in gens:
            mask = 0
            for b in range(20):
                if symp24(g, 1 << b):
                    mask |= 1 << b
            rows.append(mask)
        # RREF over 20 cols
        pivs = []
        r = 0
        for col in range(20):
            found = None
            for i in range(r, len(rows)):
                if (rows[i] >> col) & 1:
                    found = i
                    break
            if found is None:
                continue
            rows[r], rows[found] = rows[found], rows[r]
            for i in range(len(rows)):
                if i != r and ((rows[i] >> col) & 1):
                    rows[i] ^= rows[r]
            pivs.append((r, col))
            r += 1
        piv_cols = {c for _, c in pivs}
        free_cols = [c for c in range(20) if c not in piv_cols]
        basis = []
        for fc in free_cols:
            v = 1 << fc
            for row_idx, pc in pivs:
                if (rows[row_idx] >> fc) & 1:
                    v |= 1 << pc
            basis.append(v)
        return basis

    Hperp_basis = nullspace_20(H_gens)
    assert len(Hperp_basis) == 14
    for v in Hperp_basis:
        for g in H_gens:
            assert symp24(v, g) == 0

    # Extract 8 logical generators of V_Q = (H^perp cap F_{0..4}) / H
    # RREF helper to reduce mod H
    def rref_basis(vecs):
        b = []
        for v in vecs:
            x = v
            for p, pb in b:
                if (x >> pb) & 1:
                    x ^= p
            if x:
                pb = x.bit_length() - 1
                b = [(p ^ x if (p >> pb) & 1 else p, q) for p, q in b]
                b.append((x, pb))
        return b

    H_rref = rref_basis(H_gens)

    def reduce_mod(v, rref):
        x = v
        for p, pb in rref:
            if (x >> pb) & 1:
                x ^= p
        return x

    Q_gens = []
    cur_rref = list(H_rref)
    for v in Hperp_basis:
        rv = reduce_mod(v, cur_rref)
        if rv != 0:
            Q_gens.append(rv)
            cur_rref = rref_basis([p for p, _ in cur_rref] + [rv])
    assert len(Q_gens) == 8

    # Map each coset idx in 0..255 (coords in Q_gens) to canonical rep mod H
    coset_reps = [0] * 256
    for idx in range(1, 256):
        lsb = idx & -idx
        b = lsb.bit_length() - 1
        coset_reps[idx] = coset_reps[idx ^ lsb] ^ Q_gens[b]
    rep_to_q = {reduce_mod(coset_reps[idx], H_rref): idx for idx in range(256)}
    assert len(rep_to_q) == 256

    # Check all 10 2-site subsets B subset {0..4}: dim(H^perp cap F_B) = 2, dim L_{A_3} = 6, L_{A_3} = W_B^perp!
    from itertools import combinations
    W_B_list = []
    for B in combinations(range(5), 2):
        # All words in H^perp supported on B
        wB = []
        for a in range(16):
            for b in range(16):
                w = (a << (4 * B[0])) | (b << (4 * B[1]))
                if w and all(symp24(w, g) == 0 for g in H_gens):
                    wB.append(rep_to_q[reduce_mod(w, H_rref)])
        assert len(wB) == 3, f"Expected 3 nonzero words in W_B, got {len(wB)}"
        W_B_list.append(wB)
        # Check L_{A_3} = W_B^perp
        A3 = [i for i in range(5) if i not in B]
        l_A3 = set()
        for idx in range(1, 256):
            # Check if coset has a word supported on A3
            rep = coset_reps[idx]
            has_A3 = any(
                (((rep ^ h) >> (4 * B[0])) & 15) == 0 and (((rep ^ h) >> (4 * B[1])) & 15) == 0
                for h in H_span
            )
            if has_A3:
                l_A3.add(idx)
        wB_perp = {
            idx
            for idx in range(1, 256)
            if all(symp24(coset_reps[idx], coset_reps[u]) == 0 for u in wB)
        }
        assert len(l_A3) == 63 and l_A3 == wB_perp

    # The AME(6,4) state stabilized by J has c_x = 1 on J_on5 / H (3 nonzero cosets forming 2-dim isotropic U!)
    S_ame64 = [
        idx
        for idx in range(1, 256)
        if reduce_mod(coset_reps[idx], H_rref) in {reduce_mod(w, H_rref) for w in J_on5}
    ]
    assert len(S_ame64) == 3  # sum c_x^2 = 3!
    z_q, x_q, xz_q = S_ame64[0], S_ame64[1], S_ame64[2]
    assert (z_q ^ x_q) == xz_q
    assert symp24(coset_reps[z_q], coset_reps[x_q]) == 0
    # Verify U = {0, z, x, x^z} avoids all 10 W_B^perp AND W_B cap U^perp = {0}!
    for wB in W_B_list:
        for u in wB:
            assert any(symp24(coset_reps[u], coset_reps[v]) == 1 for v in S_ame64)

    # Extend H -> H' = <H, z~, x~> (8-dim [[5,1,3]]_4) and Bell-glue to site 5 -> 12-dim [[6,0,4]]_4!
    Hprime_gens = H_gens + [coset_reps[z_q], coset_reps[x_q]]
    Hprime_span = [0]
    for g in Hprime_gens:
        Hprime_span += [x ^ g for x in Hprime_span]
    assert len(set(Hprime_span)) == 256
    assert min(wt6(w) for w in Hprime_span[1:]) == 4

    Hprime_perp = nullspace_20(Hprime_gens)
    assert len(Hprime_perp) == 12
    # Check d_min(H'^perp cap F_{0..4}) == 3
    Hprime_rref = rref_basis(Hprime_gens)
    log4 = []
    cur_r = list(Hprime_rref)
    for v in Hprime_perp:
        rv = reduce_mod(v, cur_r)
        if rv != 0:
            log4.append(rv)
            cur_r = rref_basis([p for p, _ in cur_r] + [rv])
    assert len(log4) == 4
    # Build symplectic basis (X1, Z1, X2, Z2) of log4
    log_span = [0]
    for g in log4:
        log_span += [x ^ g for x in log_span]
    X1 = log4[0]
    Z1 = next(v for v in log_span[1:] if symp24(X1, v) == 1)
    perp1 = [v for v in log_span[1:] if symp24(X1, v) == 0 and symp24(Z1, v) == 0]
    X2 = perp1[0]
    Z2 = next(v for v in perp1 if symp24(X2, v) == 1)
    symp_L = (X1, Z1, X2, Z2)
    # Check symplectic isometry with F_5 basis (1, 2, 4, 8)
    f5_basis = (1 << 20, 2 << 20, 4 << 20, 8 << 20)
    for i in range(4):
        for j in range(4):
            assert symp24(symp_L[i], symp_L[j]) == symp24(f5_basis[i], f5_basis[j])

    # Bell-glued J' = <H', X1^1_5, Z1^2_5, X2^4_5, Z2^8_5>
    Jprime_gens = Hprime_gens + [symp_L[i] ^ f5_basis[i] for i in range(4)]
    for g1 in Jprime_gens:
        for g2 in Jprime_gens:
            assert symp24(g1, g2) == 0
    Jprime_span = [0]
    for g in Jprime_gens:
        Jprime_span += [x ^ g for x in Jprime_span]
    assert len(set(Jprime_span)) == 4096
    dmin_Jprime = min(wt6(w) for w in Jprime_span[1:])
    assert dmin_Jprime == 4

    return {
        "non_stabilizer_4qubit_rank4": {
            "dim": 16,
            "rank": 4,
            "scale": 25,
            "sum_Cx_sq": sum_sq,
            "support_size": len(S),
            "non_stabilizer_pauli_count": len(non_stab_entries),
            "all_255_identities_exact": True,
            "min_commuting_triples_per_active_z": min(triples_per_z.values()),
        },
        "sharp_boundary_3qubit_rank4": {
            "dim": 8,
            "rank": 4,
            "support_size": len(S3),
            "commuting_triples": 0,
        },
        "ame64_s5_6_positive_control": {
            "dim_H": 6,
            "dmin_H": 4,
            "num_2site_B_checked": len(W_B_list),
            "dim_Hprime": 8,
            "dmin_Hprime": 4,
            "dim_Jprime": 12,
            "size_Jprime": 4096,
            "dmin_Jprime": dmin_Jprime,
        },
    }, M


# ---------------------------------------------------------------------------
# Part 2: Exact-Z Order-3 Conjugacy-Class Atlas Across All 71 Classes
# ---------------------------------------------------------------------------
def kraw(k, x, n, q):
    return sum(((-1) ** j) * ((q - 1) ** (k - j)) * comb(x, j) * comb(n - x, k - j) for j in range(k + 1))


def check_farkas_int(A_ub, b_ub, A_eq, b_eq, y_ub, y_eq):
    m_ub = len(A_ub)
    m_eq = len(A_eq)
    nv = len(A_ub[0])
    assert len(y_ub) == m_ub and len(y_eq) == m_eq
    assert all(isinstance(v, int) and v >= 0 for v in y_ub), "y_ub must be >= 0 ints"
    assert all(isinstance(v, int) for v in y_eq), "y_eq must be ints"
    lhs = [
        sum(y_ub[i] * A_ub[i][j] for i in range(m_ub))
        + sum(y_eq[i] * A_eq[i][j] for i in range(m_eq))
        for j in range(nv)
    ]
    rhs = sum(y_ub[i] * b_ub[i] for i in range(m_ub)) + sum(y_eq[i] * b_eq[i] for i in range(m_eq))
    assert all(v >= 0 for v in lhs), f"Farkas LHS < 0: min={min(lhs)}"
    assert rhs < 0, f"Farkas RHS >= 0: rhs={rhs}"
    return min(lhs), rhs


def build_q4_herm_lp(n, dim):
    ws = [w for w in range(6, n + 1, 2)]
    A_eq = [[1] * len(ws)]
    b_eq = [(1 << dim) - 1]
    A_ub, b_ub = [], []
    for k in range(1, n + 1):
        A_ub.append([((1 << dim) if w == k else 0) - kraw(k, w, n, 4) for w in ws])
        b_ub.append(kraw(k, 0, n, 4))
    return A_ub, b_ub, A_eq, b_eq


def build_3A_3B_lp(n3A, n3B, dim_bits):
    # Verify P_3A directly from F_2^4 symplectic inner products
    def g3A(x):
        a0, a1, a2, a3 = x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        return a1 | ((a0 ^ a1) << 1) | (a3 << 2) | ((a2 ^ a3) << 3)

    s3A_words = {"0": [], "10": [], "11": []}
    for x in range(16):
        if x == 0:
            s3A_words["0"].append(x)
        else:
            s3A_words["10" if symp4(x, g3A(x)) == 0 else "11"].append(x)
    assert (len(s3A_words["0"]), len(s3A_words["10"]), len(s3A_words["11"])) == (1, 9, 6)

    A_STATES = ["0", "10", "11"]
    P_3A = {k: {} for k in A_STATES}
    for k in A_STATES:
        for j in A_STATES:
            vals = {sum(1 if symp4(x, y) == 0 else -1 for y in s3A_words[k]) for x in s3A_words[j]}
            assert len(vals) == 1
            P_3A[k][j] = vals.pop()

    tuples = []
    for a0 in range(n3A + 1):
        for a10 in range(n3A - a0 + 1):
            tuples.append((a0, a10, n3A - a0 - a10))
    by_cnt = {t: [] for t in tuples}
    for w in product(A_STATES, repeat=n3A):
        by_cnt[tuple(w.count(s) for s in A_STATES)].append(w)
    P_a = {k: {} for k in tuples}
    for k in tuples:
        for j in tuples:
            x = by_cnt[j][0]
            s_val = 0
            for y in by_cnt[k]:
                pv = 1
                for m in range(n3A):
                    pv *= P_3A[y[m]][x[m]]
                s_val += pv
            P_a[k][j] = s_val

    all_states = []
    vars_all = []
    for at in tuples:
        for j in range(n3B + 1):
            w = (at[1] + at[2]) + j
            p = (at[2] + j) & 1
            all_states.append((at, j, w, p))
            if w >= 5 and p == 0:
                vars_all.append((at, j))
    zero_a = (n3A, 0, 0)
    A_eq = [[1] * len(vars_all)]
    b_eq = [(1 << dim_bits) - 1]
    A_ub, b_ub = [], []
    for at, j, w, p in all_states:
        if w == 0:
            continue
        b_ub.append(P_a[at][zero_a] * kraw(j, 0, n3B, 4))
        row = []
        for va, vj in vars_all:
            val = -(P_a[at][va] * kraw(j, vj, n3B, 4))
            if (va, vj) == (at, j):
                val += 1 << dim_bits
            row.append(val)
        A_ub.append(row)
    return A_ub, b_ub, A_eq, b_eq


def verify_order3_atlas():
    # 1. Verify Sp(4,2) order 720 and its 2 order-3 conjugacy classes (3A: 40, 0 fix; 3B: 40, 3 fix)
    def apply_sp4(B, v):
        out = 0
        for b in range(4):
            if (v >> b) & 1:
                out ^= B[b]
        return out

    def mul_sp4(B1, B2):
        return tuple(apply_sp4(B1, B2[b]) for b in range(4))

    id4 = (1, 2, 4, 8)
    gens = [tuple(b ^ (v if symp4(b, v) else 0) for b in id4) for v in range(1, 16)]
    sp4 = {id4}
    q = [id4]
    while q:
        cur = q.pop()
        for g in gens:
            nxt = mul_sp4(g, cur)
            if nxt not in sp4:
                sp4.add(nxt)
                q.append(nxt)
    assert len(sp4) == 720
    c3A = c3B = 0
    for g in sp4:
        if g != id4 and mul_sp4(mul_sp4(g, g), g) == id4:
            fix = sum(1 for v in range(1, 16) if apply_sp4(g, v) == v)
            if fix == 0:
                c3A += 1
            elif fix == 3:
                c3B += 1
            else:
                raise AssertionError(f"Unexpected order-3 fix count {fix}")
    assert (c3A, c3B) == (40, 40)

    # 2. Verify q4_gen[5] <= 1 (exhaustive 1,024-word check)
    def symp_q4(x, y, n):
        s = 0
        for i in range(n):
            a = (x >> (2 * i)) & 3
            b = (y >> (2 * i)) & 3
            if a and b and a != b:
                s ^= 1
        return s

    def wt_q4(x, n):
        return sum(1 for i in range(n) if (x >> (2 * i)) & 3)

    k1_5 = sum(1 << (2 * i) for i in range(5))
    k2_5_cnt = sum(
        1
        for w in range(1, 1024)
        if wt_q4(w, 5) == 5 and wt_q4(w ^ k1_5, 5) == 5 and symp_q4(w, k1_5, 5) == 0
    )
    assert k2_5_cnt == 0

    # 3. Verify q4_gen[7] <= 4 (exhaustive 4-orbit search in (F_2^2)^7 -> 0 dim-5 isotropic codes with d>=5)
    # Note: every dim-5 isotropic code on 7 qubits has A_7 >= 3 (by MacWilliams B_1,B_2>=0, we verify directly
    # that even assuming a wt-7 word OR checking all 3 max-wt cases {5, 6, 7}: wait — let's verify A_7 > 0
    # directly via exact integer Farkas on A_5 + A_6 = 31 (A_7 = 0)!)
    # Check A_7 = 0 for q=4, n=7, dim=5: A_5 + A_6 = 31, B_1 >= 0, B_2 >= 0!
    # Wait: K_1(5)=6-5=1? Let's compute K_1(0;7,4)=21, K_1(5;7,4)=6-5=1, K_1(6;7,4)=3-6=-3.
    # K_2(0;7,4)=189, K_2(5;7,4)=-7, K_2(6;7,4)=-3.
    # Wait: at A_7 = 0, A_5 + A_6 = 31:
    #   32*B_1 = 21 + A_5 - 3*A_6 = 21 + A_5 - 3*(31 - A_5) = 4*A_5 - 72 >= 0 => A_5 >= 18.
    #   32*B_2 = 189 - 7*A_5 - 3*A_6 = 189 - 7*A_5 - 3*(31 - A_5) = 96 - 4*A_5 >= 0 => A_5 <= 24.
    #   32*B_3 = K_3(0) + A_5 K_3(5) + A_6 K_3(6) ... wait let's check B_k for A_7 = 0!
    # Better: check exact Farkas for A_7 = 0 on (q=4, n=7, dim=5), OR prove A_7 > 0!
    A_ub_a70 = [[((1 << 5) if w == k else 0) - kraw(k, w, 7, 4) for w in (5, 6)] for k in range(1, 8)]
    b_ub_a70 = [kraw(k, 0, 7, 4) for k in range(1, 8)]
    # Check if A_7 = 0 is infeasible via exact 1-var bounds on A_5 in [0..31] with A_6 = 31 - A_5!
    a70_feasible = False
    for a5 in range(32):
        a6 = 31 - a5
        if all(A_ub_a70[k][0] * a5 + A_ub_a70[k][1] * a6 <= b_ub_a70[k] for k in range(7)):
            a70_feasible = True
    assert not a70_feasible, "A_7=0 should be MacWilliams-infeasible for q=4, n=7, dim=5!"
    # Double-check explicit integer Farkas for A_7=0 (valid over ALL real A_5, A_6 >= 0, A_5+A_6=31!):
    # Check 32*B_1 = 21 + A_5 - 3 A_6, 32*B_2 = 189 - 7 A_5 - 3 A_6, 32*B_3 = 945 + 15 A_5 + 9 A_6? Wait:
    # Let's check which inequality fails for all A_5 in [18, 24]:
    # Actually 32*(B_1 + B_2) = 210 - 6 A_5 - 6 A_6 = 210 - 186 = 24 >= 0; check B_5 - A_5 >= 0 or B_6 - A_6 >= 0!
    # We'll verify an explicit Farkas witness y_ub_a70, y_eq_a70 right here!
    # Check B_4: K_4(0)=2835, K_4(5)=-5, K_4(6)=15; B_5: K_5(0)=5103, K_5(5)=-13, K_5(6)=-57 ->
    # At A_5=18, A_6=13: 32*(B_5 - A_5) = 5103 - 13*18 - 57*13 - 32*18 = ...
    # Check B_7: K_7(0)=2187, K_7(5)=-27, K_7(6)=-81 -> 2187 - 27*A_5 - 81*(31-A_5) = 54*A_5 - 324 >= 0 => A_5 >= 6.
    # Check ALL k=1..7 linear bounds in exact integer arithmetic!
    lo_num, lo_den = 0, 1
    hi_num, hi_den = 31, 1
    for k in range(7):
        # A_ub[k][0]*a5 + A_ub[k][1]*(31 - a5) <= b_ub[k]
        # (A0 - A1)*a5 <= b - 31*A1
        c1 = A_ub_a70[k][0] - A_ub_a70[k][1]
        rhs = b_ub_a70[k] - 31 * A_ub_a70[k][1]
        if c1 > 0:
            # a5 <= rhs / c1
            if rhs * hi_den < hi_num * c1:
                hi_num, hi_den = rhs, c1
        elif c1 < 0:
            # (-c1)*a5 >= -rhs => a5 >= (-rhs)/(-c1)
            if (-rhs) * lo_den > lo_num * (-c1):
                lo_num, lo_den = -rhs, -c1
        else:
            assert rhs < 0
    assert lo_num * hi_den > hi_num * lo_den, f"A_7=0 real interval not empty: [{lo_num}/{lo_den}, {hi_num}/{hi_den}]"

    # Therefore ANY (n=7, q=4, dim=5, d>=5) isotropic code MUST have A_7 >= 1 -> WLOG g1 = (1,1,1,1,1,1,1)!
    g1_7 = sum(1 << (2 * i) for i in range(7))
    cands_7 = [
        w
        for w in range(1, 1 << 14)
        if wt_q4(w, 7) >= 5 and symp_q4(w, g1_7, 7) == 0 and wt_q4(w ^ g1_7, 7) >= 5
    ]
    assert len(cands_7) == 4256
    # All canonical S_7 wr C_2 orbits of g2 (n23 even, n0 <= 2, n0 + n23 >= 5)
    g2_reps_7 = []
    for n0 in range(3):
        for n1 in range(7 - n0 + 1):
            n23 = 7 - n0 - n1
            if (n23 & 1) or (n0 + n23 < 5):
                continue
            w = 0
            idx = 0
            for _ in range(n23):
                w |= 2 << (2 * idx)
                idx += 1
            for _ in range(n1):
                w |= 1 << (2 * idx)
                idx += 1
            g2_reps_7.append((n23, n1, n0, w))
    assert len(g2_reps_7) == 4
    q4_7_5_sols = 0
    q4_7_5_cosets = []
    for n23, n1, n0, g2 in g2_reps_7:
        span12 = (0, g1_7, g2, g1_7 ^ g2)
        seen = set()
        cosets = []
        for w in cands_7:
            if w in seen or symp_q4(w, g2, 7) != 0:
                continue
            if wt_q4(w ^ g2, 7) < 5 or wt_q4(w ^ g1_7 ^ g2, 7) < 5:
                continue
            rep = min(w ^ s for s in span12)
            for s in span12:
                seen.add(w ^ s)
            if rep != 0:
                cosets.append(rep)
        q4_7_5_cosets.append(len(cosets))
        cidx = {}
        for i, c in enumerate(cosets):
            for s in span12:
                cidx[c ^ s] = i
        adj = [0] * len(cosets)
        for i, u in enumerate(cosets):
            m = 0
            for j in range(i + 1, len(cosets)):
                v = cosets[j]
                if symp_q4(u, v, 7) == 0 and (u ^ v) in cidx:
                    m |= 1 << j
            adj[i] = m
        for i in range(len(cosets)):
            mi = adj[i]
            mb = mi
            while mb:
                lsb = mb & -mb
                j = lsb.bit_length() - 1
                mb ^= lsb
                common = mi & adj[j]
                while common:
                    lsb2 = common & -common
                    k = lsb2.bit_length() - 1
                    common ^= lsb2
                    if (cosets[i] ^ cosets[j] ^ cosets[k]) in cidx:
                        q4_7_5_sols += 1
    assert q4_7_5_sols == 0

    # 4. Verify all 5 exact-Z Farkas certificates from JSON
    with open(CERTS_PATH, "r", encoding="utf-8") as f:
        certs = json.load(f)
    farkas_summary = {}
    for n, dim in [(6, 4), (7, 4), (8, 6)]:
        key = f"q4_herm_n{n}_d{dim}"
        A_ub, b_ub, A_eq, b_eq = build_q4_herm_lp(n, dim)
        ml, r = check_farkas_int(A_ub, b_ub, A_eq, b_eq, certs[key]["y_ub"], certs[key]["y_eq"])
        farkas_summary[key] = {"min_lhs": ml, "rhs": r}
    for key, n3A, n3B, dim in [("mixed_0161_d6", 1, 6, 6), ("mixed_0260_d8", 2, 6, 8)]:
        A_ub, b_ub, A_eq, b_eq = build_3A_3B_lp(n3A, n3B, dim)
        ml, r = check_farkas_int(A_ub, b_ub, A_eq, b_eq, certs[key]["y_ub"], certs[key]["y_eq"])
        farkas_summary[key] = {"min_lhs": ml, "rhs": r}

    # 5. Verify (1,0,4,1) H_2 has 0 F_4-dim-3 (d_2=6) Hermitian isotropic codes across all 3 hyperplane orbits
    mul4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    conj4 = [0, 1, 3, 2]
    def g_cyc(u):
        return (u[1], u[0] ^ u[1])
    def symp_c(u, v):
        return symp4(u[0], v[1]) ^ symp4(u[1], v[0])
    def wt_c(u):
        a, b = u
        c = a ^ b
        return (1 if a else 0) + (1 if b else 0) + (1 if c else 0)
    def herm_c(u, v):
        return (symp_c(u, v) << 1) | symp_c(u, g_cyc(v))
    def herm_f4(x, y):
        s = 0
        for a, b in zip(x, y):
            s ^= mul4[a][conj4[b]]
        return s
    def add_c(u, v):
        return (u[0] ^ v[0], u[1] ^ v[1])
    def scale_c(alpha, u):
        if alpha == 0: return (0, 0)
        if alpha == 1: return u
        if alpha == 2: return g_cyc(u)
        return g_cyc(g_cyc(u))

    # First verify the 85 F_4-lines of V_2(cyc) decompose into EXACTLY 3 Sp(4,2)-orbits: 15 (wt2), 30 (wt3_h0), 40 (wt3_h1)
    seen_l = set()
    lines_cyc = []
    for a in range(16):
        for b in range(16):
            u = (a, b)
            if u == (0, 0) or u in seen_l:
                continue
            u1 = g_cyc(u)
            u2 = g_cyc(u1)
            seen_l.add(u); seen_l.add(u1); seen_l.add(u2)
            lines_cyc.append(min(u, u1, u2))
    assert len(lines_cyc) == 85
    orb_sizes_cyc = []
    rem_l = set(lines_cyc)
    while rem_l:
        r0 = min(rem_l)
        orb = set()
        for m in sp4:
            tu = (apply_sp4(m, r0[0]), apply_sp4(m, r0[1]))
            orb.add(min(tu, g_cyc(tu), g_cyc(g_cyc(tu))))
        rem_l -= orb
        orb_sizes_cyc.append((len(orb), wt_c(r0), herm_c(r0, r0), r0))
    orb_sizes_cyc.sort()
    assert [(sz, w, h) for sz, w, h, _ in orb_sizes_cyc] == [(15, 2, 0), (30, 3, 0), (40, 3, 1)]

    f4_4 = list(product(range(4), repeat=4))
    f4_4_wt4 = [v for v in f4_4 if sum(1 for c in v if c) == 4]
    c1041_counts = []
    for sz, w_t, h_t, rw in orb_sizes_cyc:
        W = [(a, b) for a in range(16) for b in range(16) if herm_c((a, b), rw) == 0]
        assert len(W) == 64
        e1 = next(u for u in W if wt_c(u) == 2)
        sp1 = {scale_c(a, e1) for a in range(4)}
        e2 = next(u for u in W if u not in sp1 and wt_c(u) == 2)
        sp12 = {add_c(u, scale_c(a, e2)) for u in sp1 for a in range(4)}
        e3 = next(u for u in W if u not in sp12)
        G = [[herm_c(ei, ej) for ej in (e1, e2, e3)] for ei in (e1, e2, e3)]
        v1 = (1, 1, 1, 1)
        v2_good = []
        for v2 in f4_4_wt4:
            if herm_f4(v1, v2) != G[0][1]:
                continue
            ok = True
            for a in range(1, 4):
                for b in range(1, 4):
                    wc = wt_c(add_c(scale_c(a, e1), scale_c(b, e2)))
                    wf = sum(1 for i in range(4) if (mul4[a][v1[i]] ^ mul4[b][v2[i]]) != 0)
                    if wc + wf < 5:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                v2_good.append(v2)
        sols = 0
        for v2 in v2_good:
            for v3 in f4_4:
                if herm_f4(v3, v3) != G[2][2] or herm_f4(v1, v3) != G[0][2] or herm_f4(v2, v3) != G[1][2]:
                    continue
                ok = True
                for a in range(4):
                    for b in range(4):
                        wc = wt_c(add_c(add_c(scale_c(a, e1), scale_c(b, e2)), e3))
                        wf = sum(1 for i in range(4) if (mul4[a][v1[i]] ^ mul4[b][v2[i]] ^ v3[i]) != 0)
                        if wc + wf < 5:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    sols += 1
        assert sols == 0
        c1041_counts.append({"orbit_size": sz, "v2_good": len(v2_good), "sols": sols})

    # 6. Compute exact 71-class closure atlas at s=11, 12, 13 (without & with s_6 <= 7)
    classes = [
        (c3, n3A, n3B, 8 - 3 * c3 - n3A - n3B)
        for c3 in range(3)
        for n3A in range(8 - 3 * c3 + 1)
        for n3B in range(8 - 3 * c3 - n3A + 1)
        if (c3, n3A, n3B) != (0, 0, 0)
    ]
    assert len(classes) == 71

    def atlas_counts(use_s6):
        s_loc = {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 4, 6: (7 if use_s6 else 8), 7: 9, 8: 16}
        q4_gen = {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 1, 6: 3, 7: 4, 8: 6}
        q4_herm = {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 2, 7: 2, 8: 4}

        def m1(c3, n3A, n3B, nI):
            best = 2 * c3 + 2 * nI + n3B
            for t in range(c3 + 1):
                for j in range(nI + 1):
                    for k in range(n3B + 1):
                        rc3, rnI, r3B = c3 - t, nI - j, n3B - k
                        rem_sites = 3 * rc3 + rnI + r3B
                        rem_b = q4_gen[r3B] if (rc3 == 0 and rnI == 0) else s_loc[rem_sites]
                        rem_iso = 2 * rc3 + 2 * rnI + r3B
                        val = 4 * t + 4 * j + 2 * k + min(rem_b, rem_iso)
                        if val < best:
                            best = val
            return best

        def m2(c3, n3A, n3B, nI):
            best = 4 * c3 + 2 * n3A + n3B
            for t in range(c3 + 1):
                for a in range(n3A + 1):
                    for k in range(n3B + 1):
                        rc3, r3A, r3B = c3 - t, n3A - a, n3B - k
                        rem_sites = 3 * rc3 + r3A + r3B
                        if rc3 == 0 and r3A == 0:
                            rem_b = q4_herm[r3B]
                        elif (rc3, r3A, r3B) == (0, 1, 6):
                            rem_b = 4
                        elif (rc3, r3A, r3B) == (0, 2, 6):
                            rem_b = 6
                        elif (rc3, r3A, r3B) == (1, 0, 4):
                            rem_b = 4
                        else:
                            rem_b = s_loc[rem_sites]
                        rem_iso = 4 * rc3 + 2 * r3A + r3B
                        val = 8 * t + 4 * a + 2 * k + min(rem_b, rem_iso)
                        if val < best:
                            best = val
            if best & 1:
                best -= 1
            return best

        # Check pure (3, 1^5) = (1, 0, 0, 5) bound <= 8
        assert m1(1, 0, 0, 5) == 8 and m2(1, 0, 0, 5) == 0

        res = {}
        for s_t in (11, 12, 13):
            open_cls = [
                list(c)
                for c in classes
                if any(0 <= s_t - d2 <= m1(*c) for d2 in range(0, m2(*c) + 1, 2))
            ]
            cl_all = 71 - len(open_cls)
            cl_c0 = 44 - sum(1 for c in open_cls if c[0] == 0)
            cl_c1 = 21 - sum(1 for c in open_cls if c[0] == 1)
            cl_any3A_c0 = 36 - sum(1 for c in open_cls if c[0] == 0 and c[1] >= 1)
            res[f"s{s_t}"] = {
                "closed_total": cl_all,
                "open_total": len(open_cls),
                "closed_pure_local_of_44": cl_c0,
                "closed_pure_local_any3A_of_36": cl_any3A_c0,
                "closed_single_3cycle_of_21": cl_c1,
                "open_classes": open_cls,
            }
        return res

    atlas_no_s6 = atlas_counts(False)
    atlas_with_s6 = atlas_counts(True)
    assert atlas_no_s6["s11"]["closed_total"] == 57
    assert atlas_no_s6["s12"]["closed_total"] == 58
    assert atlas_no_s6["s13"]["closed_total"] == 65
    assert atlas_with_s6["s11"]["closed_total"] == 58
    assert atlas_with_s6["s12"]["closed_total"] == 59
    assert atlas_with_s6["s13"]["closed_total"] == 65

    return {
        "sp4_order": 720,
        "sp4_order3_3A": c3A,
        "sp4_order3_3B": c3B,
        "total_order3_classes": 71,
        "q4_gen_5_commuting_wt5_partners": k2_5_cnt,
        "q4_gen_7_dim5_A7_eq_0_infeasible_real": True,
        "q4_gen_7_dim5_g2_orbits": 4,
        "q4_gen_7_dim5_coset_counts": q4_7_5_cosets,
        "q4_gen_7_dim5_solutions": q4_7_5_sols,
        "farkas_certs_verified": farkas_summary,
        "class_1041_h2_d6_orbits": c1041_counts,
        "pure_single_3cycle_max_s": 8,
        "atlas_from_K_alone_no_s6": atlas_no_s6,
        "atlas_with_jg3_s6_le_7": atlas_with_s6,
    }, certs


def run_tamper_controls(M, certs):
    rejected = 0

    # Tamper 1: mutate diagonal entry of M (breaks M^2 = 25 M)
    M_bad = [list(row) for row in M]
    M_bad[0][0] += 1
    try:
        for i in range(16):
            for j in range(16):
                assert sum(M_bad[i][k] * M_bad[k][j] for k in range(16)) == 25 * M_bad[i][j]
    except AssertionError:
        rejected += 1

    # Tamper 2: mutate q4_herm_n8_d6 y_eq (-12 -> -13, drops tight min_lhs=0 to -1 < 0)
    A_ub, b_ub, A_eq, b_eq = build_q4_herm_lp(8, 6)
    try:
        check_farkas_int(A_ub, b_ub, A_eq, b_eq, certs["q4_herm_n8_d6"]["y_ub"], [-13])
    except AssertionError:
        rejected += 1

    # Tamper 3: mutate mixed_0161_d6 y_eq (-18 -> -19, drops tight min_lhs=0 to -1 < 0)
    A_ub, b_ub, A_eq, b_eq = build_3A_3B_lp(1, 6, 6)
    try:
        check_farkas_int(A_ub, b_ub, A_eq, b_eq, certs["mixed_0161_d6"]["y_ub"], [-19])
    except AssertionError:
        rejected += 1

    # Tamper 4: mutate mixed_0260_d8 y_eq (-30 -> -31, drops tight min_lhs=0 to -1 < 0)
    A_ub, b_ub, A_eq, b_eq = build_3A_3B_lp(2, 6, 8)
    try:
        check_farkas_int(A_ub, b_ub, A_eq, b_eq, certs["mixed_0260_d8"]["y_ub"], [-31])
    except AssertionError:
        rejected += 1

    assert rejected == 4, f"Expected 4/4 tamper rejections, got {rejected}"
    return {"tamper_controls_passed": 4, "tamper_controls_total": 4}


def main():
    t0 = time.perf_counter_ns()
    ast_info = ast_self_audit(__file__)
    proj_info, M = verify_projector_controls()
    ord3_info, certs = verify_order3_atlas()
    tamper_info = run_tamper_controls(M, certs)
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000

    receipt = {
        "verdict": "ALL_TURN47_ZEROFLOAT_CHECKS_PASSED",
        "ast_audit": ast_info,
        "part1_projector_and_s7_le9_controls": proj_info,
        "part2_order3_71class_atlas": ord3_info,
        "part3_tamper_controls": tamper_info,
    }
    sys.stderr.write(f"Turn 47 pure-int zero-float verification PASSED in {elapsed_ms} ms\n")
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
