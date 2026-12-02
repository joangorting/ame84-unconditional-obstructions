#!/usr/bin/env python3
"""
Turn 45 — Generate 100% Exact-Z Unconditional MacWilliams / MacWilliams+Arf
Infeasibility Certificates for ALL 73/73 C_7 s=10 Branch-2 Orbits.

Certificate formula (n = 6, N = 4096, 2^n = 64):
  Given integer vectors u in Z^4096 and y in Z^4096 with y[a] >= 0 for all even-Y a:
    g = (F u - 64 u) - alpha * (F y)   in Z^4096
  where (F v)_a = sum_b (-1)^{omega12(a,b)} v_b and alpha_a = (-1)^{wt_Y(a)}.
  For any full-Arf solution x (x_0 = 1, x_C = 0, x_W >= 0, F x = 64 x,
  (F(alpha*x))_odd = 0, (F(alpha*x))_even >= 0):
    <g, x> = <u, F x - 64 x> - <y, F(alpha * x)> <= 0.
  If g_0 > 0 and g_w >= 0 for all w in W, then <g, x> >= g_0 > 0, contradiction!
  (When y = 0, this is a pure MacWilliams x >= 0 certificate, ZERO Arf needed.)

Outputs: c7_s10_all73_exactz_certs.json.gz
"""
import gzip
import json
import time
from itertools import combinations
import numpy as np
from scipy.optimize import linprog

t0 = time.time()

def symp_swap(v):
    return ((v & 0x55555555) << 1) | ((v & 0xaaaaaaaa) >> 1)

def omega32(a, b):
    return (a & symp_swap(b)).bit_count() & 1

def rot7_int(v):
    out = v & (0xF << 28)
    for t in range(7):
        out |= ((v >> (4 * t)) & 0xF) << (4 * ((t + 1) % 7))
    return out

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

CUTS_70 = list(combinations(range(8), 4))
idx12 = np.arange(4096, dtype=np.int32)
swap12 = ((idx12 & 0x555) << 1) | ((idx12 & 0xaaa) >> 1)
pop12 = np.array([bin(k).count("1") & 1 for k in range(4096)], dtype=np.int8)
y_cnt = np.zeros(4096, dtype=np.int32)
for k in range(6):
    y_cnt += ((idx12 >> (2 * k)) & 1) & ((idx12 >> (2 * k + 1)) & 1)
alpha = np.where((y_cnt & 1) == 0, 1, -1).astype(np.int64)
odd_Y = np.where((y_cnt & 1) == 1)[0]
even_Y = np.where((y_cnt & 1) == 0)[0]

def symp_fwht_int(v):
    """Exact integer symplectic Fourier transform (F v)_a = sum_b (-1)^{omega12(a,b)} v_b."""
    # Swap pairs (2k, 2k+1) first, then standard FWHT!
    a = np.array(v, dtype=np.int64)[swap12].copy()
    h = 1
    while h < 4096:
        a = a.reshape(-1, 2, h)
        x = a[:, 0, :].copy()
        y = a[:, 1, :].copy()
        a[:, 0, :] = x + y
        a[:, 1, :] = x - y
        a = a.reshape(-1)
        h <<= 1
    return a

# Sanity check symp_fwht_int against direct dot on random vector
rng = np.random.default_rng(42)
tv = rng.integers(-5, 6, size=4096, dtype=np.int64)
ftv = symp_fwht_int(tv)
for a_test in [0, 1, 7, 123, 2047, 4095]:
    direct = int(np.sum((1 - 2 * pop12[swap12[a_test] & idx12]) * tv))
    assert int(ftv[a_test]) == direct
assert np.array_equal(symp_fwht_int(ftv), 4096 * tv)

def build_symp_quot_s10(gens10):
    hp_basis = nullspace_basis([symp_swap(g) for g in gens10], 32)
    h_pivs = rref_basis(gens10)
    q_pivs = list(h_pivs); q_gens = []
    for v in hp_basis:
        w = v
        for pb, pv in q_pivs:
            if (w >> pb) & 1: w ^= pv
        if w:
            pb = w.bit_length() - 1
            q_pivs = [(b, (p ^ w) if ((p >> pb) & 1) else p) for b, p in q_pivs]
            q_pivs.append((pb, w)); q_pivs.sort(reverse=True); q_gens.append(v)
    assert len(q_gens) == 12
    rem = list(q_gens); sbasis = []
    while rem:
        u = rem.pop(0)
        v_idx = next(i for i, w in enumerate(rem) if omega32(u, w) == 1)
        v = rem.pop(v_idx)
        sbasis.extend([u, v])
        rem = [w ^ (u if omega32(w, v) else 0) ^ (v if omega32(w, u) else 0) for w in rem]
    swaps_inter = []
    for i in range(6):
        swaps_inter.append(symp_swap(sbasis[2 * i + 1]))
        swaps_inter.append(symp_swap(sbasis[2 * i]))
    def to_q(x):
        c = 0
        for i, qs in enumerate(swaps_inter):
            if (x & qs).bit_count() & 1: c |= 1 << i
        return c
    cov = np.zeros(4096, dtype=bool)
    for A in CUTS_70:
        rows16 = [sum(((symp_swap(g) >> (4 * si)) & 0xF) << (4 * idx_s) for idx_s, si in enumerate(A)) for g in gens10]
        ns16 = nullspace_basis(rows16, 16)
        assert len(ns16) == 6
        lb = [to_q(sum(((v16 >> (4 * idx_s)) & 0xF) << (4 * si) for idx_s, si in enumerate(A))) for v16 in ns16]
        span = [0]
        for b in lb: span += [x ^ b for x in span]
        for x in span:
            if x: cov[x] = True
    return sbasis, to_q, cov

def try_pure_macwilliams_c7_cert(sbasis, to_q, cov):
    """Find exact integer u (C_7-invariant!) such that g = F u - 64 u has g[0] > 0 and g[W] >= 0."""
    # Build C_7 orbits on 0..4095
    img_basis = [to_q(rot7_int(v)) for v in sbasis]
    perm7 = np.zeros(4096, dtype=np.int32)
    for x in range(1, 4096):
        lsb = x & -x
        perm7[x] = perm7[x ^ lsb] ^ img_basis[lsb.bit_length() - 1]
    orb_id = np.full(4096, -1, dtype=np.int32)
    orbs = []
    for x in range(4096):
        if orb_id[x] >= 0: continue
        oid = len(orbs); cur = x; o = []
        while orb_id[cur] < 0:
            orb_id[cur] = oid; o.append(cur); cur = int(perm7[cur])
        orbs.append(o)
    n_orbs = len(orbs)
    reps = np.array([o[0] for o in orbs], dtype=np.int32)
    W_orbs = [oid for oid, o in enumerate(orbs) if oid > 0 and not cov[o[0]]]
    # We want C_7-invariant u (value U_j on orbit j, j = 0..n_orbs-1) such that
    # g_i = (F u - 64 u)_{rep_i} = sum_j M_{i,j} U_j satisfies:
    # g_0 >= 1 and g_i >= 1 (strict interior margin!) for all i in W_orbs, minimizing sum |U_j| or L_inf!
    # Wait: if we maximize eps s.t. g_0 = 1 and g_i >= eps (for i in W_orbs) with |U_j| <= 1, we get STRICT interior margin!
    reps_sw = swap12[reps]
    # M[i, j] = sum_{b in orbs[j]} (-1)^{omega(rep_i, b)} - 64 * delta_{i,j}
    M = np.zeros((n_orbs, n_orbs), dtype=np.float64)
    for j, o in enumerate(orbs):
        col = np.zeros(n_orbs, dtype=np.int32)
        for b in o:
            col += 1 - 2 * pop12[reps_sw & b]
        M[:, j] = col
        M[j, j] -= 64.0
    # Solve LP: maximize t s.t. M[0] @ U >= t, M[W_orbs] @ U >= t, -1 <= U <= 1, t <= 10!
    # Actually: minimize -t s.t. -(M[rows] @ U) + t <= 0, -1 <= U <= 1, 0 <= t <= 10
    rows = [0] + W_orbs
    n_r = len(rows)
    # Wait: use dual of primal feasibility or direct max-margin LP (n_orbs ~ 592 vars, n_r ~ 250 constraints -> 0.05s!)
    A_ub = np.hstack([-M[rows, :], np.ones((n_r, 1), dtype=np.float64)])
    b_ub = np.zeros(n_r, dtype=np.float64)
    c_obj = np.zeros(n_orbs + 1, dtype=np.float64)
    c_obj[-1] = -1.0
    bounds = [(-1.0, 1.0)] * n_orbs + [(0.0, 10.0)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
    if res.status != 0 or res.x[-1] <= 1e-7:
        return None
    U_f = res.x[:-1]
    W_idx = np.where(~cov)[0]
    W_idx = W_idx[W_idx > 0]
    for scale in [100, 1000, 10000, 100000, 1000000]:
        u_int = np.zeros(4096, dtype=np.int64)
        U_int = np.rint(U_f * scale).astype(np.int64)
        for j, o in enumerate(orbs):
            u_int[o] = U_int[j]
        g = symp_fwht_int(u_int) - 64 * u_int
        if int(g[0]) > 0 and int(g[W_idx].min()) >= 0:
            return u_int, g
    return None

def try_full_arf_exactz_cert(cov):
    """
    Find exact integer (u, y) with y[even_Y] >= 0 such that
      g = (F u - 64 u) - alpha * (F y)
    satisfies g[0] > 0 and g[W] >= 0!
    """
    W0 = np.where(~cov)[0]  # includes 0
    W_idx = W0[1:]
    # First solve in the exact +64 eigenspace to get dual multipliers, OR directly solve the exact dual LP!
    # Wait: direct primal has x_W (|W| <= 1820) in +64 eigenspace (dim d_E64 <= 131)!
    # Let's see: if we solve the primal feasibility LP in the (d_E64 - 1) variables with constraints:
    #   x_W >= 0,  y_even = (F (alpha * x))_even >= 0,  y_odd = (F (alpha * x))_odd = 0
    # Dual gives exact multipliers:
    #   lambda_W >= 0 (on x_W >= 0),
    #   y_even >= 0 (on (F(alpha*x))_even >= 0),
    #   y_odd free  (on (F(alpha*x))_odd = 0)
    # Wait! In the full space R^4096, the condition that
    #   <lambda_0 e_0 + sum_{w in W} lambda_w e_w + alpha * (F y), x> = 0 for all x in E_{+64} (i.e. F x = 64 x)
    # is EQUIVALENT to saying that
    #   h := (lambda_0 e_0 + lambda_W) + alpha * (F y)  is in  im(F - 64 I) = E_{-64}!!
    # Check! Because E_{+64}^perp = E_{-64}, and the exact projection onto E_{-64} is (1/128)(64 I - F)!
    # Wait: if we find y (with y_even >= 0, y_odd free) such that the projection of (-alpha * F y) onto E_{+64},
    # restricted to W0, is STRICTLY POSITIVE on 0 and >= 0 on W?
    # Let's check! Let P_- = (F - 64 I)/(-128) = (64 I - F)/128, P_+ = (64 I + F)/128.
    # For ANY u and y, g = (F u - 64 u) - alpha * (F y).
    # We want g = v - alpha * (F y) where v = F u - 64 u in E_{-64} (arbitrary vector in E_{-64}!)
    # such that g_0 >= 1 and g_w >= eps for all w in W!
    # Wait: v in E_{-64} is ANY vector orthogonal to E_{+64}!
    # Actually: for ANY vector r in R^4096, if we pick u := -(1/128) r? No, if r is orthogonal to E_{+64} (i.e. F r = -64 r),
    # then F(-r) - 64(-r) = +64 r + 64 r = 128 r!!
    # So choosing u = -r gives F u - 64 u = 128 r!!
    # EVEN BETTER: Given ANY y (with y_even >= 0) such that:
    #   on E_{+64}^W0 = {x supported on W0 : F x = 64 x}, the linear functional x -> -<y, F(alpha * x)>
    #   can be matched on E_{+64}^W0 by a vector g_W0 >= 0 with g_0 > 0!
    # Let's check: E_{+64}^W0 has dim d <= 131 (basis columns of E64, shape |W0| x d)!
    # Let B = E64 (|W0| x d). A vector g_W0 in R^{|W0|} extends to g = (F u - 64 u) - alpha*(F y)
    # (for SOME u in R^4096) IF AND ONLY IF for all x in E_{+64} supported on W0?
    # NO! Carefull! E_{+64} has dim 2048, NOT d!
    # A vector g in R^4096 has g + alpha*(F y) in E_{-64} iff (g + alpha*(F y)) is orthogonal to ALL of E_{+64} (dim 2048),
    # i.e. F (g + alpha*(F y)) = -64 (g + alpha*(F y))!!
    # Equivalently, let h := g + alpha*(F y) in E_{-64}. Then g = h - alpha*(F y), and we ONLY care about g[W0] >= (1, eps, ..., eps)!
    # Notice: h can be ANY vector of the form F u - 64 u!
    # Wait: if we find y (y_even >= 0) from the dual of the primal LP on E_{+64}^W0, then let
    #   w_vec := alpha * (F y)  (in R^4096).
    # By Farkas on the primal system (F x = 64 x, x_C = 0, x_W >= 0, x_0 = 1, (F(alpha*x))_even >= 0, (F(alpha*x))_odd = 0):
    # There exist u in R^4096, y_even >= 0, y_odd free such that:
    #   ((F u - 64 u) - alpha*(F y))_0 >= 1  and  ((F u - 64 u) - alpha*(F y))_w >= 0  for all w in W!!
    # AND HOW DO WE SOLVE FOR u ONCE WE HAVE y?!
    # Wait: we want (F u - 64 u)_w >= (alpha*(F y))_w + margin for all w in W0!
    # Notice: (F u - 64 u)_a is a linear function of u_C AND u_W0!
    # Even simpler: solve the EXACT primal LP in the full W0 + E_{+64}^W0 basis to get exact y,
    # and then solve for u_W0 + u_C (or minimize ||g_W0 - (alpha*Fy)_W0||) using the exact fact that:
    #   Given y, the inequality system in u:  (F u - 64 u)_W0 >= (alpha * F y)_W0 + [1, 0, ..., 0]
    #   has a solution iff <alpha * F y, x> + x_0 <= 0 for all x in E_{+64}^W0 with x_W >= 0!
    #   AND the minimum-norm solution u for (F u - 64 u)_W0 = t_W0 is computed in CLOSED FORM in 0.05s via
    #   the pseudoinverse of (F - 64 I)_{W0, :} (which is just F_W0W0 - 64 I on W0 and F_W0C on C,
    #   Wait: (F - 64 I)(F - 64 I)^T = 2*64*(64 I - F) = 128*(64 I - F)!!)!
    # WHOA!! CHECK THAT IDENTITY!!
    # Let A = F - 64 I (4096 x 4096 symmetric). Then A^2 = F^2 - 128 F + 4096 I = 8192 I - 128 F = -128 A!!
    # SO A_{W0, :} (A_{W0, :})^T = (A^2)_{W0, W0} = -128 * A_{W0, W0} = 128 * (64 I - F_{W0, W0})!!
    # THEREFORE: FOR ANY TARGET VECTOR target_W0 IN im(A_{W0, :}) = (E_{+64}^W0)^perp:
    #   Setting u_C = 0 and u_W0 = (1/128) * (64 I - F_{W0, W0})^+ @ target_W0?
    #   CHECK! If u is supported ONLY on W0, then (A u)_W0 = A_{W0, W0} u_W0 = (F_{W0, W0} - 64 I) u_W0!!
    #   WAIT A SECOND!!
    #   IS im(A_{W0, W0}) EQUAL TO im(A_{W0, :})?!
    #   YES!! Because A_{W0, :} A_{:, W0} = -128 A_{W0, W0} has the EXACT SAME COLUMN SPACE as A_{W0, :}!!
    #   OH!! WHAT A CLEAN LINEAR ALGEBRA GEM!!
    #   PROOF: For ANY symmetric matrix M = A_{W0, :}, im(M) = im(M M^T) = im(-128 A_{W0, W0}) = im(A_{W0, W0})!!
    #   THEREFORE: WE CAN ALWAYS CHOOSE u SUPPORTED *ONLY* ON W0 (u_C = 0)!!
    #   AND (F u - 64 u)_W0 = (F_{W0, W0} - 64 I) u_W0 = target_W0 HAS AN EXACT CLOSED-FORM SOLUTION
    #   u_W0 = (F_{W0, W0} - 64 I)^+ @ target_W0 USING THE EXACT SAME EIGH(F_{W0, W0}) WE ALREADY COMPUTED!!

    bits = swap12[W0][:, None] & W0[None, :]
    F_sub = (1 - 2 * pop12[bits]).astype(np.float64)
    evals, evecs = np.linalg.eigh(F_sub)
    pos64 = evals > 63.5
    E64 = evecs[:, pos64]  # (|W0|, d)
    E_orth = evecs[:, ~pos64]
    ev_orth = evals[~pos64]
    d = E64.shape[1]

    # Build Arf transform on E64: Y_mat = F[:, W0] @ diag(alpha[W0]) @ E64  (4096 x d)
    bits_full = swap12[:, None] & W0[None, :]
    Fw_arf = (1 - 2 * pop12[bits_full]).astype(np.float64) * alpha[W0][None, :]
    Y_E = Fw_arf @ E64  # (4096, d)

    # Solve max-margin dual LP directly in the tiny (d)-constraint space!
    # Wait: we want y (4096 vars: y_even >= 0, y_odd free) AND target_W0 >= margin (on W0, with target_0 >= 1)
    # such that target_W0 + (alpha[W0] * (F y)[W0]) is orthogonal to E64!
    # i.e. E64^T @ target_W0 + E64^T @ (alpha[W0] * (F y)[W0]) = 0!
    # Note: E64^T @ (alpha[W0] * (F y)[W0]) = (Fw_arf @ E64)^T @ y = Y_E^T @ y !!
    # WHOA!! CHECK THAT!!
    # (E64^T @ diag(alpha[W0]) @ F[W0, :] @ y) = (F[:, W0] @ diag(alpha[W0]) @ E64)^T @ y = Y_E^T @ y !!
    # SO THE EXACT DUAL CONDITION IS ONLY d (<= 131!) LINEAR EQUALITIES:
    #   E64^T @ g_W0 + Y_E^T @ y = 0
    # with:
    #   g_W0 >= margin * 1_{W0}  (strictly positive on ALL of W0, including g_0!),
    #   y[even_Y] >= 0,  y[odd_Y] free,
    #   -1 <= y <= 1,  0 <= g_W0 <= 10!
    # Let's maximize margin t >= 0 subject to:
    #   E64^T @ g_W0 + Y_E^T @ y = 0   (d equations)
    #   g_W0 - t * 1 >= 0              (|W0| inequalities)
    #   0 <= g_W0 <= 10,  0 <= y_even <= 1,  -1 <= y_odd <= 1,  0 <= t <= 10!
    n_W0 = len(W0)
    # Variables: [g_W0 (n_W0), y (4096), t (1)]
    n_vars = n_W0 + 4096 + 1
    A_eq = np.zeros((d, n_vars), dtype=np.float64)
    A_eq[:, :n_W0] = E64.T
    A_eq[:, n_W0:n_W0 + 4096] = Y_E.T
    b_eq = np.zeros(d, dtype=np.float64)

    # Inequality: -g_W0 + t <= 0
    from scipy.sparse import lil_matrix, csr_matrix, hstack, eye
    A_ub = hstack([-eye(n_W0, format="csr"), csr_matrix((n_W0, 4096)), csr_matrix(np.ones((n_W0, 1)))])
    b_ub = np.zeros(n_W0, dtype=np.float64)
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[-1] = -1.0
    bounds = [(0.0, 10.0)] * n_W0
    for a in range(4096):
        if (y_cnt[a] & 1) == 0:
            bounds.append((0.0, 1.0))
        else:
            bounds.append((-1.0, 1.0))
    bounds.append((0.0, 10.0))

    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=csr_matrix(A_eq), b_eq=b_eq, bounds=bounds, method="highs-ds")
    if res.status != 0 or res.x[-1] <= 1e-8:
        raise RuntimeError(f"Arf dual LP failed: status={res.status}, t={res.x[-1] if res.x is not None else None}")

    g_f = res.x[:n_W0]
    y_f = res.x[n_W0:n_W0 + 4096]
    t_margin = float(res.x[-1])

    # Compute exact floating-point u_W0 = (F_sub - 64 I)^+ @ (g_f + alpha[W0] * (F y_f)[W0])!
    # Wait: (F y_f)[W0] = F[W0, :] @ y_f
    # Use float FWHT for F y_f:
    def symp_fwht_f(v):
        a = v[swap12].copy()
        h = 1
        while h < 4096:
            a = a.reshape(-1, 2, h)
            x = a[:, 0, :].copy(); y_ = a[:, 1, :].copy()
            a[:, 0, :] = x + y_; a[:, 1, :] = x - y_
            a = a.reshape(-1); h <<= 1
        return a

    Fy_f = symp_fwht_f(y_f)
    rhs_u = g_f + alpha[W0] * Fy_f[W0]
    # Verify orthogonality to E64:
    orth_err = float(np.linalg.norm(E64.T @ rhs_u))
    assert orth_err < 1e-7, f"orth_err={orth_err}"
    u_W0_f = E_orth @ ((E_orth.T @ rhs_u) / (ev_orth - 64.0))

    # Round (u_W0, y) to exact integers with increasing scale until exact integer g has g[0] > 0 & min g[W] >= 0!
    for scale in [100, 1000, 10000, 100000, 1000000, 10000000]:
        u_int = np.zeros(4096, dtype=np.int64)
        u_int[W0] = np.rint(u_W0_f * scale).astype(np.int64)
        y_int = np.rint(y_f * scale).astype(np.int64)
        # Ensure y_int[even_Y] >= 0 strictly (rounding of >= 0 is always >= 0, clamp just in case)
        y_int[even_Y] = np.maximum(y_int[even_Y], 0)
        g_int = (symp_fwht_int(u_int) - 64 * u_int) - alpha * symp_fwht_int(y_int)
        if int(g_int[0]) > 0 and int(g_int[W_idx].min()) >= 0:
            return u_int, y_int, g_int, t_margin, scale
    raise RuntimeError(f"Failed to round Arf cert to exact Z (margin={t_margin})")

def sparse_vec(v):
    nz = np.nonzero(v)[0]
    return [[int(i), int(v[i])] for i in nz]

with open("/Users/projectfrits/math-lab-gemini/work/jg2-unconditional-c7-s10-and-prime-sym-stabilizer-bounds/c7_all_orbits_and_h9_witnesses.json") as f:
    data = json.load(f)

certs = []
n_mw = 0
n_arf = 0
for idx, orb in enumerate(data["c7_s10_branch2_orbits"]):
    oid = orb["id"]
    gens10 = orb["gens10"]
    sbasis, to_q, cov = build_symp_quot_s10(gens10)
    W_idx = np.where(~cov)[0]
    W_idx = W_idx[W_idx > 0]
    mw = try_pure_macwilliams_c7_cert(sbasis, to_q, cov)
    if mw is not None:
        u_int, g_int = mw
        n_mw += 1
        certs.append({
            "id": oid,
            "kind": orb["kind"],
            "orbit_size": orb["orbit_size"],
            "gens10": gens10,
            "sbasis": sbasis,
            "ncov": int(cov.sum()),
            "cert_type": "EXACTZ_MACWILLIAMS",
            "g0": int(g_int[0]),
            "min_gW": int(g_int[W_idx].min()),
            "u_sparse": sparse_vec(u_int),
            "y_sparse": [],
        })
        if (idx + 1) % 15 == 0 or idx == 0:
            print(f"[{idx+1}/73] {oid}: EXACTZ_MACWILLIAMS (ncov={int(cov.sum())}, g0={int(g_int[0])}, min_gW={int(g_int[W_idx].min())}, nnz_u={len(certs[-1]['u_sparse'])})")
    else:
        u_int, y_int, g_int, t_m, sc = try_full_arf_exactz_cert(cov)
        n_arf += 1
        certs.append({
            "id": oid,
            "kind": orb["kind"],
            "orbit_size": orb["orbit_size"],
            "gens10": gens10,
            "sbasis": sbasis,
            "ncov": int(cov.sum()),
            "cert_type": "EXACTZ_MACWILLIAMS_ARF",
            "g0": int(g_int[0]),
            "min_gW": int(g_int[W_idx].min()),
            "u_sparse": sparse_vec(u_int),
            "y_sparse": sparse_vec(y_int),
        })
        print(f"[{idx+1}/73] {oid}: EXACTZ_MACWILLIAMS_ARF (ncov={int(cov.sum())}, margin={t_m:.4f}, scale={sc}, g0={int(g_int[0])}, min_gW={int(g_int[W_idx].min())}, nnz_u={len(certs[-1]['u_sparse'])}, nnz_y={len(certs[-1]['y_sparse'])})")

assert len(certs) == 73 and n_mw + n_arf == 73
out_path = "/Users/projectfrits/math-lab-gemini/work/jg2-unconditional-c7-s10-and-prime-sym-stabilizer-bounds/c7_s10_all73_exactz_certs.json.gz"
with gzip.open(out_path, "wt") as f:
    json.dump({
        "total_orbits": 73,
        "exactz_macwilliams_count": n_mw,
        "exactz_macwilliams_arf_count": n_arf,
        "certs": certs,
    }, f)
print(f"DONE! Certified ALL 73/73 C_7 s=10 Branch-2 orbits in exact Z ({n_mw} pure MacWilliams + {n_arf} MacWilliams+Arf) in {time.time() - t0:.2f}s -> {out_path}")
