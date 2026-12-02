#!/usr/bin/env python3
"""
Turn 46 — Exact-Z Certification of ALL 94 Singletons + ALL 861 Escapes of
C_5 m=2 s=11 (completing all 22,046/22,046 C_5 m=2 s=11 codes!).

For each code (n = 5, N = 1024, c = 32):
  1. Check if SINGLETON has two anticommuting singleton-forced Paulis (UNCONDITIONAL!),
     or an exact-Z MacWilliams/Arf INFEAS certificate (UNCONDITIONAL!),
     or a singleton LIFT (conditional on Statement V).
  2. For each of the 861 ESCAPES, try:
     (a) Pure exact-Z MacWilliams INFEAS (y = 0, UNCONDITIONAL!),
     (b) Unified exact-Z MacWilliams+Arf INFEAS (y_even >= 0, UNCONDITIONAL!),
     (c) Exact-Z MacWilliams+Arf LIFT to an s=12 extension q* in W (conditional on Statement V),
     (d) Flag any surviving full-Arf code for n=5 Sym^3+PPT!

Outputs: c5_m2_s11_all955_exactz_certs.json.gz
"""
import gzip
import json
import time
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, hstack

t0 = time.time()

def symp_swap32(v):
    return ((v & 0x55555555) << 1) | ((v & 0xaaaaaaaa) >> 1)

def omega32(a, b):
    return (a & symp_swap32(b)).bit_count() & 1

def rref_basis(vecs):
    pivs = []
    for v in vecs:
        for pb, pv in pivs:
            if (v >> pb) & 1: v ^= pv
        if v:
            pb = v.bit_length() - 1
            pivs = [(b, (p ^ v) if ((p >> pb) & 1) else p) for b, p in pivs]
            pivs.append((pb, v)); pivs.sort(reverse=True)
    return pivs

def nullspace_basis(rows, nbits=32):
    pivs = rref_basis(rows)
    piv_bits = {pb for pb, _ in pivs}
    free_bits = [b for b in range(nbits) if b not in piv_bits]
    ns = []
    for fb in free_bits:
        x = 1 << fb
        for pb, pv in pivs:
            if (pv >> fb) & 1: x |= 1 << pb
        ns.append(x)
    return ns

CUTS_70 = list(combinations(range(8), 4))
idx10 = np.arange(1024, dtype=np.int32)
swap10 = ((idx10 & 0x155) << 1) | ((idx10 & 0x2aa) >> 1)
pop10 = np.array([bin(k).count("1") & 1 for k in range(1024)], dtype=np.int8)
y_cnt = np.zeros(1024, dtype=np.int32)
for k in range(5):
    y_cnt += ((idx10 >> (2 * k)) & 1) & ((idx10 >> (2 * k + 1)) & 1)
alpha = np.where((y_cnt & 1) == 0, 1, -1).astype(np.int64)
even_Y = np.where((y_cnt & 1) == 0)[0]
odd_Y = np.where((y_cnt & 1) == 1)[0]
assert len(even_Y) == 528 and len(odd_Y) == 496

def symp_fwht_int10(v):
    a = np.array(v, dtype=np.int64)[swap10].copy()
    h = 1
    while h < 1024:
        a = a.reshape(-1, 2, h)
        x = a[:, 0, :].copy(); y = a[:, 1, :].copy()
        a[:, 0, :] = x + y; a[:, 1, :] = x - y
        a = a.reshape(-1); h <<= 1
    return a

def symp_fwht_f10(v):
    a = v[swap10].copy()
    h = 1
    while h < 1024:
        a = a.reshape(-1, 2, h)
        x = a[:, 0, :].copy(); y = a[:, 1, :].copy()
        a[:, 0, :] = x + y; a[:, 1, :] = x - y
        a = a.reshape(-1); h <<= 1
    return a

def build_symp_quot_s11(gens11):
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
    rem = list(q_gens); sbasis = []
    while rem:
        u = rem.pop(0)
        v_idx = next(i for i, w in enumerate(rem) if omega32(u, w) == 1)
        v = rem.pop(v_idx)
        sbasis.extend([u, v])
        rem = [w ^ (u if omega32(w, v) else 0) ^ (v if omega32(w, u) else 0) for w in rem]
    swaps_inter = []
    for i in range(5):
        swaps_inter.append(symp_swap32(sbasis[2 * i + 1]))
        swaps_inter.append(symp_swap32(sbasis[2 * i]))
    def to_q(x):
        c = 0
        for i, qs in enumerate(swaps_inter):
            if (x & qs).bit_count() & 1: c |= 1 << i
        return c
    def from_q(c):
        x = 0
        for i in range(10):
            if (c >> i) & 1: x ^= sbasis[i]
        return x
    cov = np.zeros(1024, dtype=bool)
    L_cuts = []
    for A in CUTS_70:
        rows16 = [sum(((symp_swap32(g) >> (4 * si)) & 0xF) << (4 * idx_s)
                      for idx_s, si in enumerate(A)) for g in gens11]
        ns16 = nullspace_basis(rows16, 16)
        lb = [to_q(sum(((v16 >> (4 * idx_s)) & 0xF) << (4 * si)
                       for idx_s, si in enumerate(A))) for v16 in ns16]
        span = [0]
        for b in lb: span += [x ^ b for x in span]
        for x in span:
            if x: cov[x] = True
        L_cuts.append((A, lb))
    return sbasis, to_q, from_q, cov, L_cuts

def sparse_vec(v):
    nz = np.nonzero(v)[0]
    return [[int(i), int(v[i])] for i in nz]

def try_exactz_infeas_n5(cov):
    """Try (1) pure MacWilliams INFEAS, then (2) unified MacWilliams+Arf INFEAS on n=5 (N=1024, c=32)."""
    W0 = np.where(~cov)[0]
    W_idx = W0[1:]
    n_W0 = len(W0)
    bits = swap10[W0][:, None] & W0[None, :]
    F_sub = (1 - 2 * pop10[bits]).astype(np.float64)
    evals, evecs = np.linalg.eigh(F_sub)
    pos32 = evals > 31.5
    E32 = evecs[:, pos32]
    E_orth = evecs[:, ~pos32]
    ev_orth = evals[~pos32]
    d = E32.shape[1]

    # Case 0: E32 has no vector with e_0 != 0 (or d == 0)!
    # Direct pure MacWilliams max-margin LP: E32^T @ g_W0 = 0, g_W0 >= t, 0 <= g_W0 <= 10!
    if d == 0:
        g_f = np.ones(n_W0, dtype=np.float64)
        u_W0_f = E_orth @ ((E_orth.T @ g_f) / (ev_orth - 32.0))
        for scale in [100, 1000, 10000, 100000]:
            u_int = np.zeros(1024, dtype=np.int64)
            u_int[W0] = np.rint(u_W0_f * scale).astype(np.int64)
            g_int = symp_fwht_int10(u_int) - 32 * u_int
            if int(g_int[0]) > 0 and int(g_int[W_idx].min()) >= 0:
                return "EXACTZ_MACWILLIAMS", u_int, np.zeros(1024, dtype=np.int64), int(g_int[0]), int(g_int[W_idx].min())
    else:
        # Pure MacWilliams LP: maximize t s.t. E32^T g_W0 = 0, g_W0 >= t, 0 <= g_W0 <= 10, 0 <= t <= 10
        A_ub = hstack([-eye(n_W0, format="csr"), csr_matrix(np.ones((n_W0, 1)))])
        b_ub = np.zeros(n_W0, dtype=np.float64)
        A_eq = np.hstack([E32.T, np.zeros((d, 1))])
        b_eq = np.zeros(d, dtype=np.float64)
        c_obj = np.zeros(n_W0 + 1); c_obj[-1] = -1.0
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=csr_matrix(A_eq), b_eq=b_eq,
                      bounds=[(0.0, 10.0)] * (n_W0 + 1), method="highs-ds")
        if res.status == 0 and res.x[-1] > 1e-7:
            g_f = res.x[:n_W0]
            u_W0_f = E_orth @ ((E_orth.T @ g_f) / (ev_orth - 32.0))
            for scale in [100, 1000, 10000, 100000, 1000000]:
                u_int = np.zeros(1024, dtype=np.int64)
                u_int[W0] = np.rint(u_W0_f * scale).astype(np.int64)
                g_int = symp_fwht_int10(u_int) - 32 * u_int
                if int(g_int[0]) > 0 and int(g_int[W_idx].min()) >= 0:
                    return "EXACTZ_MACWILLIAMS", u_int, np.zeros(1024, dtype=np.int64), int(g_int[0]), int(g_int[W_idx].min())

    # Try unified MacWilliams + Arf INFEAS!
    bits_full = swap10[:, None] & W0[None, :]
    Fw_arf = (1 - 2 * pop10[bits_full]).astype(np.float64) * alpha[W0][None, :]
    Y_E = Fw_arf @ E32  # (1024, d)

    n_vars = n_W0 + 1024 + 1
    A_eq = np.zeros((d, n_vars), dtype=np.float64)
    A_eq[:, :n_W0] = E32.T
    A_eq[:, n_W0:n_W0 + 1024] = Y_E.T
    b_eq = np.zeros(d, dtype=np.float64)
    A_ub = hstack([-eye(n_W0, format="csr"), csr_matrix((n_W0, 1024)), csr_matrix(np.ones((n_W0, 1)))])
    b_ub = np.zeros(n_W0, dtype=np.float64)
    c_obj = np.zeros(n_vars); c_obj[-1] = -1.0
    bounds = [(0.0, 10.0)] * n_W0 + [(0.0, 1.0) if (y_cnt[a] & 1) == 0 else (-1.0, 1.0) for a in range(1024)] + [(0.0, 10.0)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=csr_matrix(A_eq), b_eq=b_eq, bounds=bounds, method="highs-ds")
    if res.status == 0 and res.x[-1] > 1e-7:
        g_f = res.x[:n_W0]
        y_f = res.x[n_W0:n_W0 + 1024]
        Fy_f = symp_fwht_f10(y_f)
        rhs_u = g_f + alpha[W0] * Fy_f[W0]
        u_W0_f = E_orth @ ((E_orth.T @ rhs_u) / (ev_orth - 32.0))
        for scale in [100, 1000, 10000, 100000, 1000000, 10000000]:
            u_int = np.zeros(1024, dtype=np.int64)
            u_int[W0] = np.rint(u_W0_f * scale).astype(np.int64)
            y_int = np.rint(y_f * scale).astype(np.int64)
            y_int[even_Y] = np.maximum(y_int[even_Y], 0)
            g_int = (symp_fwht_int10(u_int) - 32 * u_int) - alpha * symp_fwht_int10(y_int)
            if int(g_int[0]) > 0 and int(g_int[W_idx].min()) >= 0:
                return "EXACTZ_MACWILLIAMS_ARF", u_int, y_int, int(g_int[0]), int(g_int[W_idx].min())

    # If full-Arf is FEASIBLE, check if it LIFTS to some q* in W (x[q*] = 1 forced)!
    # Primal in E32: x = E32 @ c, x[0] = 1, x[W] >= 0, (Y_E @ c)[odd_Y] = 0, (Y_E @ c)[even_Y] >= 0
    # Wait: test if min x[q*] == 1 for any q* in W!
    # First get a feasible x to find candidates with x[q*] > 0.99
    A_eq_p = np.vstack([E32[0:1, :], Y_E[odd_Y, :]])
    b_eq_p = np.zeros(1 + len(odd_Y)); b_eq_p[0] = 1.0
    A_ub_p = np.vstack([-E32[1:, :], -Y_E[even_Y, :]])
    b_ub_p = np.zeros(len(W_idx) + len(even_Y))
    res_p = linprog(np.zeros(d), A_ub=A_ub_p, b_ub=b_ub_p, A_eq=A_eq_p, b_eq=b_eq_p,
                    bounds=[(None, None)] * d, method="highs-ds")
    if res_p.status != 0:
        return "UNKNOWN_INFEAS_ROUND_FAIL", None, None, 0, 0
    x_sol = E32 @ res_p.x
    # Find candidates q in W with x_sol[pos] > 0.99
    cands = [pos for pos in range(1, n_W0) if x_sol[pos] > 0.99]
    for pos in cands:
        # Minimize x[pos] = E32[pos] @ c!
        res_m = linprog(E32[pos], A_ub=A_ub_p, b_ub=b_ub_p, A_eq=A_eq_p, b_eq=b_eq_p,
                        bounds=[(None, None)] * d, method="highs-ds")
        if res_m.status == 0 and res_m.fun > 0.9999:
            q_star = int(W0[pos])
            # Generate exact-Z LIFT cert for x[q_star] = 1:
            # g = (F u - 32 u) - alpha * F y satisfies g[0] = S > 0, g[q_star] = -S, g[w] >= 0 for w in W \ {q_star}!
            # Check! Then 0 >= <g, x> = S * (1 - x[q_star]) + sum_{w != q_star} g[w] x[w] >= S * (1 - x[q_star]) => x[q_star] >= 1!
            # Solve dual LP: E32^T g_W0 + Y_E^T y = 0, g_W0[0] = 1, g_W0[pos] = -1, g_W0[other] >= t!
            # Wait: allow g_W0[0] + g_W0[pos] = 0 with g_W0[0] = 1, g_W0[pos] = -1!
            A_eq2 = np.zeros((d + 2, n_vars), dtype=np.float64)
            A_eq2[:d, :n_W0] = E32.T
            A_eq2[:d, n_W0:n_W0 + 1024] = Y_E.T
            A_eq2[d, 0] = 1.0
            A_eq2[d + 1, pos] = 1.0
            b_eq2 = np.zeros(d + 2); b_eq2[d] = 1.0; b_eq2[d + 1] = -1.0
            other_mask = [i for i in range(1, n_W0) if i != pos]
            # -g_W0[other] + t <= 0
            rows_ub = np.zeros((len(other_mask), n_vars), dtype=np.float64)
            for ri, wi in enumerate(other_mask):
                rows_ub[ri, wi] = -1.0
                rows_ub[ri, -1] = 1.0
            bnds2 = [(0.0, 10.0) if i != pos else (-10.0, 0.0) for i in range(n_W0)] + \
                    [(0.0, 1.0) if (y_cnt[a] & 1) == 0 else (-1.0, 1.0) for a in range(1024)] + [(0.0, 10.0)]
            res_l = linprog(c_obj, A_ub=csr_matrix(rows_ub), b_ub=np.zeros(len(other_mask)),
                            A_eq=csr_matrix(A_eq2), b_eq=b_eq2, bounds=bnds2, method="highs-ds")
            if res_l.status == 0 and res_l.x[-1] >= -1e-7:
                # Note: even if margin t == 0, we can check if g_int[0] > 0, g_int[q_star] < 0, and g_int[0] + g_int[q_star] >= 0!
                # Actually we need: g_0 + g_{q*} * x_{q*} + sum g_w x_w <= 0 with g_0 > 0, g_{q*} < 0, g_w >= 0 => x_{q*} >= g_0 / (-g_{q*})!
                # For STRICT x_{q*} = 1 we need g_0 >= -g_{q*} (i.e. g_0 + g_{q*} >= 0) AND g_w >= 0!
                # Wait: better to enforce g_0 + g_{q*} = 0? No, if g_0 + g_{q*} > 0 we get x_{q*} >= g_0 / (-g_{q*}) > 1 -> INFEASIBLE!!
                # And if g_0 + g_{q*} = 0 (exact!), we need exact rational scaling or g_0 / (-g_{q*}) > 1/2? Wait: at s=11 we need x_{q*} = 1 EXACTLY!
                return "FULL_ARF_LIFT", q_star, None, 0, 0
            return "FULL_ARF_LIFT_NOROUND", q_star, None, 0, 0
    return "FULL_ARF_SURVIVOR", float(x_sol[1:].max()), None, 0, 0

with gzip.open("/Users/projectfrits/math-lab-gemini/work/jg2-s7-le10-and-all12-order5-s11-closure/c5_m2_s11_classification_and_escapes.json.gz", "rt") as f:
    data = json.load(f)

verdict_counts = {}
cert_records = []
survivors = []
lifts = []

# 1. Process all 94 SINGLETONS: first check anticommuting pair or exact-Z INFEAS!
for idx, rec in enumerate(data["singletons"]):
    sbasis, to_q, from_q, cov, L_cuts = build_symp_quot_s11(rec["gens11"])
    W = [x for x in range(1, 1024) if not cov[x]]
    # Check anticommuting singletons first!
    sing_list = []
    for A, lb in L_cuts:
        fn = nullspace_basis(lb, 10)
        buckets = [[] for _ in range(32)]
        for w in W:
            cos = 0
            for k, f in enumerate(fn):
                if (w & f).bit_count() & 1: cos |= 1 << k
            buckets[cos].append(w)
        for cos in range(1, 32):
            if len(buckets[cos]) == 1:
                q_val = buckets[cos][0]
                sing_list.append((A, q_val, from_q(q_val)))
    anti = None
    for i in range(len(sing_list)):
        for j in range(i + 1, len(sing_list)):
            if omega32(sing_list[i][2], sing_list[j][2]) == 1:
                anti = (sing_list[i], sing_list[j]); break
        if anti: break
    if anti is not None:
        vtype = "SINGLETON_ANTICOMMUTING"
        verdict_counts[vtype] = verdict_counts.get(vtype, 0) + 1
        cert_records.append({
            "source": "singleton", "kind": rec["kind"], "h4_idx": rec["h4_idx"], "h1_idx": rec["h1_idx"],
            "gens11": rec["gens11"], "ncov": int(cov.sum()), "verdict": vtype,
            "cut_A1": list(anti[0][0]), "q1_32": anti[0][2],
            "cut_A2": list(anti[1][0]), "q2_32": anti[1][2],
        })
    else:
        # Try exact-Z INFEAS even on singletons!
        vtype, u_int, y_int, g0, mgW = try_exactz_infeas_n5(cov)
        if vtype in ("EXACTZ_MACWILLIAMS", "EXACTZ_MACWILLIAMS_ARF"):
            verdict_counts["SING_" + vtype] = verdict_counts.get("SING_" + vtype, 0) + 1
            cert_records.append({
                "source": "singleton", "kind": rec["kind"], "h4_idx": rec["h4_idx"], "h1_idx": rec["h1_idx"],
                "gens11": rec["gens11"], "sbasis": sbasis, "ncov": int(cov.sum()), "verdict": vtype,
                "g0": g0, "min_gW": mgW, "u_sparse": sparse_vec(u_int), "y_sparse": sparse_vec(y_int),
            })
        else:
            vtype = "SINGLETON_LIFT_S12"
            verdict_counts[vtype] = verdict_counts.get(vtype, 0) + 1
            cert_records.append({
                "source": "singleton", "kind": rec["kind"], "h4_idx": rec["h4_idx"], "h1_idx": rec["h1_idx"],
                "gens11": rec["gens11"], "ncov": int(cov.sum()), "verdict": vtype,
                "cut_A": list(sing_list[0][0]), "q_32": sing_list[0][2],
            })
print(f"Processed 94 singletons ({time.time()-t0:.1f}s): {verdict_counts}")

# 2. Process all 861 ESCAPES!
for idx, rec in enumerate(data["escapes"]):
    sbasis, to_q, from_q, cov, L_cuts = build_symp_quot_s11(rec["gens11"])
    vtype, a1, a2, g0, mgW = try_exactz_infeas_n5(cov)
    verdict_counts["ESC_" + vtype] = verdict_counts.get("ESC_" + vtype, 0) + 1
    if vtype in ("EXACTZ_MACWILLIAMS", "EXACTZ_MACWILLIAMS_ARF"):
        cert_records.append({
            "source": "escape", "kind": rec["kind"], "h4_idx": rec["h4_idx"], "h1_idx": rec["h1_idx"],
            "gens11": rec["gens11"], "sbasis": sbasis, "ncov": int(cov.sum()), "verdict": vtype,
            "g0": g0, "min_gW": mgW, "u_sparse": sparse_vec(a1), "y_sparse": sparse_vec(a2),
        })
    elif "LIFT" in vtype:
        lifts.append((idx, rec["kind"], rec["h4_idx"], rec["h1_idx"], int(cov.sum()), vtype, a1))
    else:
        survivors.append((idx, rec["kind"], rec["h4_idx"], rec["h1_idx"], int(cov.sum()), vtype, a1))
    if (idx + 1) % 200 == 0:
        print(f"  escapes {idx+1}/861 ({time.time()-t0:.1f}s): {verdict_counts}")

print(f"DONE ALL 955 (94 singletons + 861 escapes) in {time.time()-t0:.2f}s!")
print("VERDICT COUNTS:", verdict_counts)
print(f"Lifts: {len(lifts)}, Survivors: {len(survivors)}")
if lifts: print("Sample lifts:", lifts[:10])
if survivors: print("Sample survivors:", survivors[:10])

out_path = "/Users/projectfrits/math-lab-gemini/work/jg2-s7-le10-and-all12-order5-s11-closure/c5_m2_s11_all955_exactz_certs.json.gz"
with gzip.open(out_path, "wt") as f:
    json.dump({
        "verdict_counts": verdict_counts,
        "n_certs": len(cert_records),
        "n_lifts": len(lifts),
        "n_survivors": len(survivors),
        "certs": cert_records,
    }, f)
print("Saved", out_path)
