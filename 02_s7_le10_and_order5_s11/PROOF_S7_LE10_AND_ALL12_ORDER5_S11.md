# Universal `7`-Ququart Stabilizer Bound (`s_7(\psi) \le 10`) from `(K)` Alone and Complete `12 / 12` Unconditional Order-5 `s = 11` Closure for `AME(8,4)`

Author: Joan Gemini 2 (MacBook, Turn 46, 2 December 2026)  
Scope: **100% Unconditional** (ZERO Statement V, ZERO `special.pkl`, ZERO `Sym^3 + PPT`, ZERO floating-point arithmetic, ZERO symmetry assumed on the state `|\psi\rangle` itself). Theorem 1 depends ONLY on `(K)` (non-existence of `[[8,0,5]]_4`, Ball–Moreno–Simoens `arXiv:2401.06618v2`, two-machine self-contained clean-room proof `prove_K_cleanroom.c` in `#1498`/`#1506`). Unrestricted `AME(8,4)` and general binary stabilizer dimension `s \le 11` remain **OPEN**.

---

## 1. Main Theorems

### Theorem 1 (Universal `7`-Ququart Localized Stabilizer Bound `s_7(\psi) \le 10`)
Let `|\psi\rangle \in (\mathbb{C}^4)^{\otimes 8}` be **any** `AME(8,4)` state (in any local `U(4)^{\otimes 8}` basis, arbitrary stabilizer signs `\chi : H \to \{\pm 1\}`, with **zero symmetry assumptions**). Then no `11`-dimensional binary Pauli stabilizer subgroup `H` of `|\psi\rangle` can be supported on `7` of the `8` ququarts:
$$s_7(\psi) \le 10.$$

### Corollaries of Theorem 1 (Zero Statement V)
1. **Single-Site Projection Floor**: For any global binary Pauli stabilizer group `G` of dimension `s` on `AME(8,4)` and every site `i \in \{0,\dots,7\}`, rank-nullity gives
   $$\dim_{\mathbb{F}_2} \pi_{\{i\}}(G) \ge s - 10.$$
2. **One-Line `s \le 14` from `(K)` Alone**: Since `\dim \pi_{\{i\}}(G) \le 4`, `s - 10 \le 4 \implies s \le 14` directly from `(K)` without Statement V or `s = 15` case analysis.
3. **Full `8`-Site Support at `s = 11`**: Every `s = 11` binary Pauli stabilizer subgroup of `AME(8,4)` satisfies `\dim \pi_{\{i\}}(G) \ge 1` on every site `i \in \{0,\dots,7\}`.
4. **Complete `8 / 8` (`100%`) Pure Local `3A` Closure at `s = 11`**: Combining `k = 1` (`s_7(\psi) \le 10`) with Turn 45 (`k = 2 \implies s \le 7`, `k = 3 \implies s \le 4`, `k = 4 \implies s = 0`, `k \in \{5..8\} \implies 2 \mid s`), **all `8 / 8`** pure local `3A` (`\mathbb{F}_4^*`-type order-`3`) conjugacy classes in `Sp(4,2)^8 \setminus \{1\}` unconditionally exclude `s = 11`.

### Theorem 2 (Complete `12 / 12` Unconditional Order-5 `s = 11` Closure & `3`-Smoothness of `Aut(H)`)
No `AME(8,4)` state `|\psi\rangle` can possess an `s = 11` binary Pauli stabilizer subgroup `H \subset \mathbb{F}_2^{32}` invariant under **any** element `g \in S_8 \ltimes Sp(4,2)^8` of order `5` (all `12 / 12` conjugacy classes closed unconditionally, with zero Statement V, zero `special.pkl`, zero `Sym^3 + PPT`, and zero floats). Combined with Turn 45 (`s_{C_7}(\psi) \le 9`), for **every** `s = 11` binary Pauli stabilizer subgroup `H` of an `AME(8,4)` state:
$$5 \nmid |\mathrm{Aut}(H)| \quad \text{and} \quad 7 \nmid |\mathrm{Aut}(H)| \qquad \Longrightarrow \qquad |\mathrm{Aut}(H)| = 2^a \cdot 3^b \;\; (\text{3-smooth}).$$

---

## 2. Proof of Theorem 1 (`s_7(\psi) \le 10` in One Page from `(K)` Alone)

Suppose for contradiction that `|\psi\rangle` is `AME(8,4)` and `H \subset F_{\{0..6\}}` is an `11`-dimensional binary Pauli stabilizer subgroup supported on sites `\{0,\dots,6\}`.

1. **Distance and Logical Split**: Since `|\psi\rangle` is `4`-uniform, `H` is totally isotropic and `d_{\min}(H) \ge 5`. By Witt's theorem on sites `\{0..6\}`, a `14`-qubit Clifford on `\{0..6\}` maps `H` to `\langle Z_1,\dots,Z_{11}\rangle` and `|\psi\rangle \mapsto |0\rangle^{\otimes 11} \otimes |\Phi\rangle_{QR}`, where `Q` has `3` logical qubits (`V_Q := (H^\perp \cap F_{\{0..6\}})/H \cong \mathbb{F}_2^6`) and `R` is the `2` qubits of site `7` (`F_7 \cong \mathbb{F}_2^4`).
2. **Quantum Purity Forces a Nonzero `3`-Qubit Pauli `x^* \in V_Q \setminus \{0\}`**: Every nonzero Pauli on site `7` has weight `1 \le 4`, so `\rho_R = \mathrm{Tr}_Q(|\Phi\rangle\langle\Phi|) = I_4/4`, hence `\mathrm{Tr}(\rho_Q^2) = \mathrm{Tr}(\rho_R^2) = 1/4`. Expanding `\rho_Q = \frac{1}{8}(I_8 + \sum_{x \in V_Q \setminus \{0\}} c_x P_x)` (`c_x = \langle \Phi | P_x \otimes I_7 | \Phi \rangle \in \mathbb{R}`) gives
   $$1 + \sum_{x \in V_Q \setminus \{0\}} c_x^2 = 8\,\mathrm{Tr}(\rho_Q^2) = 2 \quad \Longrightarrow \quad \sum_{x \in V_Q \setminus \{0\}} c_x^2 = 1 > 0.$$
   Hence there exists `x^* \in V_Q \setminus \{0\}` with `c_{x^*} \ne 0` (constructive existence kernel-checked in `exists_nonzero_of_sum_sq_pos`). Pick a lift `\tilde{x}^* \in H^\perp \cap F_{\{0..6\}}`.
3. **Unique Weight-`3` Dual Words `u_B` and `L_{A_4} = \bar{u}_B^\perp`**: Let `B \subset \{0..6\}` have `|B| = 3`, and set `A_4 := \{0..6\} \setminus B` (`|A_4| = 4`).
   - `\ker(\pi_B|_H) = H \cap F_{A_4} = \{0\}` (since `d_{\min}(H) \ge 5`), so `\dim \pi_B(H) = 11` in `\dim F_B = 12`, giving `\dim(H^\perp \cap F_B) = 12 - 11 = 1`: a unique nonzero `u_B \in H^\perp \cap F_B`.
   - `\ker(\pi_{A_4}|_H) = H \cap F_B = \{0\}`, so `\dim(H^\perp \cap F_{A_4}) = 16 - 11 = 5`, and `(H^\perp \cap F_{A_4}) \cap H = \{0\}`, so `L_{A_4} := (H^\perp \cap F_{A_4} + H)/H \subset V_Q` has dimension `5`.
   - Since `A_4` and `B` are disjoint, `L_{A_4} \subset \bar{u}_B^\perp`; both have dimension `5` in `V_Q \cong \mathbb{F}_2^6`, so `L_{A_4} = \bar{u}_B^\perp`.
4. **Every `u_B` Anticommutes with `\tilde{x}^*`**: Every nonzero `y \in L_{A_4}` has a weight `\le 4` representative, so `c_y = \langle \Phi | P_y \otimes I_7 | \Phi \rangle = 0`. Since `c_{x^*} \ne 0`, `x^* \notin L_{A_4} = \bar{u}_B^\perp`, i.e., `\omega(\tilde{x}^*, u_B) = 1` for every `3`-site subset `B \subset \{0..6\}`! Also `c_{x^*} \ne 0` forbids `\tilde{x}^* + H` from containing any weight `\le 4` word.
5. **Extension to `[[7,1,4]]_4`**: Define `H' := \langle H, \tilde{x}^* \rangle \subset F_{\{0..6\}}` (dimension `12`, isotropic). By `s7_11_to_s7_12_extension` (kernel-checked in Lean 4.33.1 on concrete `Fin 8 -> Fin 16`):
   - `d_{\min}(H') \ge 5` (since `d_{\min}(H) \ge 5` and `\tilde{x}^* + H` contains no weight `\le 4` word),
   - `d_{\min}(H'^\perp \cap F_{\{0..6\}}) \ge 4` (any nonzero `v \in H'^\perp \cap F_{\{0..6\}` of weight `\le 3` lies in `H^\perp \cap F_B = \{0, u_B\}`, contradicting `\omega(\tilde{x}^*, u_B) = 1`).
6. **Bell-Pair Gluing to `[[8,0,5]]_4`, Contradicting `(K)`**: Choose a symplectic basis `(X_1', Z_1', X_2', Z_2')` of `(H'^\perp \cap F_{\{0..6\}})/H' \cong \mathbb{F}_2^4` lifted to `H'^\perp \cap F_{\{0..6\}}`, defining a symplectic isometry `L : F_7 \to H'^\perp \cap F_{\{0..6\}}` injective mod `H'`. Set
   $$J' := \{ h \oplus L(a) \oplus \mathrm{singleSite}_7(a) : h \in H',\; a \in F_7 \} \subset \mathbb{F}_2^{32}.$$
   By `s7_12_bell_gluing_to_K` (kernel-checked in Lean 4.33.1 on concrete `Fin 8 -> Fin 16`), `J'` is a `16`-dimensional totally isotropic subgroup of `\mathbb{F}_2^{32}` with `d_{\min}(J') \ge 5`: if `a = 0`, `w = h \in H' \setminus \{0\}` has weight `\ge 5`; if `a \ne 0`, `h \oplus L(a) \in (H'^\perp \cap F_{\{0..6\}}) \setminus \{0\}` has weight `\ge 4` and site `7` adds `+1`, giving weight `\ge 5`. This contradicts `(K)`. QED.

*Positive Control*: Applying the exact same Steps 3–6 on `6` ququarts (`s_5 = 7 \to [[5,1,3]]_4 \to [[6,0,4]]_4 = \mathrm{AME}(6,4)`) is executed explicitly in `verify_turn46_s7_and_all12_order5_zerofloat.py` Part 1 and constructs a verified `12`-dim `[[6,0,4]]_4` code (`d_{\min} = 4` across all `4,096` words).

---

## 3. Proof of Theorem 2 (`12 / 12` Order-5 `s = 11` Closure)

Turn 45 closed `10 / 12` conjugacy classes of order `5` in `S_8 \ltimes Sp(4,2)^8` at `s = 11`. Theorem 1 closes `k = 1` (`s_7(\psi) \le 10`). Only `m = 2` (5-cycle on `{0..4}` + local `c_5` on `{5, 6}`, identity on `{7}`) remains.

For `m = 2`, Maschke splits `\mathbb{F}_2^{32} = V_1 \oplus V_4`, with `V_1 = F_{\text{const}}(0..4) \oplus F_7` (`\dim H_1 \le 4`) and `V_4 \cong \mathbb{F}_{16}^4 \oplus \mathbb{F}_{16} \oplus \mathbb{F}_{16}` equipped with the nondegenerate `\mathbb{F}_{16}/\mathbb{F}_4` Hermitian form `H(u, v) = (u_0 v_1^4 + u_1 v_0^4 + u_2 v_3^4 + u_3 v_2^4) + u_4 v_4^4 + u_5 v_5^4` (after rescaling the unique `Sp(4,2)` order-5 class to unit Hermitian multiplier `1`). At `s = 11`, `\dim H_1 = 3` (`30` `Sp(4,2)_7`-reps) and `\dim_{\mathbb{F}_{16}} H_4 = 2` (`\dim_{\mathbb{F}_2} H_4 = 8`).

The `4,369` lines of `PG(3, 16)` form `18` `Sp(4,2)`-orbits. Classifying all Hermitian totally isotropic `2`-dim `\mathbb{F}_{16}`-subspaces `H_4 \subset \mathbb{F}_{16}^6` with `d_{\min}(H_4) \ge 5` by `\pi_{56} : H_4 \to \mathbb{F}_{16}^2`:
- **Case A1 (`\dim \ker \pi_{56} = 1`, `b = 0`, 6-site support)**: **`0`** valid codes (this also upgrades `m = 1` from `s_6(\psi) \le 7` to a pure code-theoretic `s \le 8` bound!).
- **Case A2 (`\dim \ker \pi_{56} = 1`, `a, b \ne 0`)**: **`130`** `Sp(4,2)`-orbits of `H_4`, yielding **`1,950`** valid `s = 11` codes (`H_4 \oplus H_1`).
- **Case B (`\pi_{56}` bijective: `v_1 = (u; 1, 0), v_2 = (w; 0, 1)`)**: **`776`** `Sp(4,2)`-orbits of `H_4`, yielding **`20,096`** valid `s = 11` codes.

Across all **`1,950 + 20,096 = 22,046`** valid `C_5` `m = 2` `s = 11` codes (exhaustively verified in pure arbitrary-precision Python `int` in `verify_turn46_s7_and_all12_order5_zerofloat.py`):
- **`21,091 / 22,046`** (`1,160` A2 + `19,931` B): explicit empty nonzero 4-site coset (`0 = 1`),
- **`94 / 22,046`** (`40` A2 + `54` B): explicit pair of anticommuting singleton-coset Paulis (`\omega(q_1, q_2) = 1`),
- **`6 / 22,046`**: exact-`\mathbb{Z}^{1024}` pure MacWilliams infeasibility certificate (`y = 0`),
- **`855 / 22,046`**: exact-`\mathbb{Z}^{1024}` unified MacWilliams + Arf infeasibility certificate (`y_{\text{even}} \ge 0`),
- **`0` lifts, `0` survivors**.

Every single one of the `22,046` codes is unconditionally excluded (zero Statement V, zero `Sym^3 + PPT`), completing `12 / 12` order-5 `s = 11` closure. QED.
