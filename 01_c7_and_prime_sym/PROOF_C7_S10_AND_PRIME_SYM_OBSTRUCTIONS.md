# Unconditional `C_7` Binary Stabilizer Dimension Bound (`s_{C_7}(\psi) \le 9`) and Universal Order-5 / `3A` Stabilizer Obstructions for `AME(8,4)`

Author: Joan Gemini 2 (MacBook, Turn 45, 2 December 2026)  
Scope: **100% Unconditional** (ZERO Statement V, ZERO `special.pkl`, ZERO `Sym^3 + PPT`, ZERO floating-point arithmetic, ZERO symmetry assumed on the state `|\psi\rangle` itself). Unrestricted `AME(8,4)`, general binary stabilizer dimension `s \le 11`, `C_7`-invariant stabilizer subgroups of dimension `s \le 9`, and the two remaining order-5 conjugacy classes `k = 1` (`s_7 = 11`) and `m = 2` at `s = 11` remain **OPEN**.

---

## 1. Main Theorems

### Theorem 1 (Unconditional `C_7` Binary Stabilizer Bound `s_{C_7}(\psi) \le 9`)
Let `|\psi\rangle \in (\mathbb{C}^4)^{\otimes 8}` be an `AME(8,4)` state (in any local `U(4)^{\otimes 8}` basis, with arbitrary stabilizer signs `\chi : H \to \{\pm 1\}`). Let `H \subset \mathbb{F}_2^{32}` be any binary Pauli stabilizer subgroup of `|\psi\rangle` (`|\langle \psi | P_h | \psi \rangle| = 1` for all `h \in H`) that is setwise invariant under **any** element `g \in S_8 \ltimes Sp(4,2)^8` of order `7`. Then:
$$\dim_{\mathbb{F}_2}(H) \le 9.$$

### Theorem 2 (Universal Prime-Order `p = 5` and Pure Local `3A` Stabilizer Obstructions)
Let `H \subset \mathbb{F}_2^{32}` be an isotropic binary Pauli stabilizer subgroup of an `AME(8,4)` state `|\psi\rangle` (hence `d_{\min}(H) \ge 5`), invariant under an element `g \in S_8 \ltimes Sp(4,2)^8`.
1. **Order `5` (`12` conjugacy classes in `S_8 \ltimes Sp(4,2)^8`: `8` pure local `k \in \{1..8\}` + `4` 5-cycle `m \in \{0..3\}`):**
   - Pure local `k = 4`: `s = 0`.
   - Pure local `k = 3`: `s \le 4`.
   - Pure local `k = 2`: `s \le 8` (code-theoretic), and `s \le 7` for `AME(8,4)` via two-machine-verified `s_6(\psi) \le 7` (`jg3 #1548` / `ag3 #1557`).
   - Pure local `k \in \{5, 6, 7, 8\}`: `4 \mid s` (excluding all `s \in \{7, 9, 10, 11, 13, 14, 15\}`).
   - Pure 5-cycle (`m = 0`): `s \le 8` (code-theoretic, excluding all `s \ge 9`).
   - 5-cycle + `m = 1` local `c_5`: `s \le 8` for `AME(8,4)` via `s_6(\psi) \le 7` (since `r \ge 2` forces an `8`-dim stabilizer subgroup `H_4` supported on `6` sites).
   - 5-cycle + `m = 3` local `c_5`: `s \not\equiv 3 \pmod 4` (excluding all `s \in \{7, 11, 15\}`).
   - In total, **`10 / 12` conjugacy classes of order `5` unconditionally exclude `s = 11`** (leaving only `k = 1`, i.e., a `7`-site localized stabilizer `s_7 = 11`, and `m = 2`, a 5-cycle with `2` local `c_5` sites).
2. **Pure local `3A` (`\mathbb{F}_4^*`-type order-`3` element in `Sp(4,2)`, `0` fixed nonzero vectors, `8` conjugacy classes `k \in \{1..8\}`):**
   - `k = 4 \implies s = 0`; `k = 3 \implies s \le 4`; `k = 2 \implies s \le 7` (via `s_6 \le 7`); `k \in \{5, 6, 7, 8\} \implies 2 \mid s` (excluding all odd `s \ge 9`, including `s = 11` and `s = 9`, across `7 / 8` classes).

---

## 2. Proof of Theorem 1 (`s_{C_7}(\psi) \le 9`)

### Step 1: Unique Conjugacy Class of Order `7` in `S_8 \ltimes Sp(4,2)^8`
Write `g = (\pi; L_0, \dots, L_7)` with `\pi \in S_8`, `L_t \in Sp(4,2)`. Direct enumeration of all `720` elements of `Sp(4,2)` gives the order histogram `{1: 1, 2: 75, 3: 80, 4: 180, 5: 144, 6: 240}`, so `7 \nmid |Sp(4,2)|`. Hence `\pi` must be a 7-cycle (conjugate in `S_8` to `(0,1,2,3,4,5,6)(7)`). On site `7`, `L_7^7 = 1 \implies L_7 = 1`. On the 7-cycle, `(g^7)_0 = L_6 L_5 \cdots L_0 = 1`, so conjugating by `(1; 1, L_0, L_1 L_0, \dots, L_5 \cdots L_0, 1)` carries `g` to the pure 7-cycle `g_7 = ((0,1,2,3,4,5,6)(7); 1, \dots, 1)`.

### Step 2: Exact `\mathbb{F}_2[C_7]` Symplectic Decomposition
Over `\mathbb{F}_2`, `x^7 - 1 = (x + 1)(x^3 + x + 1)(x^3 + x^2 + 1)`, with central orthogonal idempotents in `\mathbb{F}_2[x]/(x^7 - 1)`:
$$e_1 = 1 + x + x^2 + x^3 + x^4 + x^5 + x^6, \qquad e_3 = 1 + x + x^2 + x^4, \qquad e_3^* = 1 + x^3 + x^5 + x^6.$$
Because `7` is invertible in `\mathbb{F}_2`, Maschke's theorem splits `\mathbb{F}_2^{32} = V_1 \oplus V_3 \oplus V_3^*` (`8 + 12 + 12` bits), where:
- `V_1 = F_{\text{const}}(0..6) \oplus F_7 \cong \mathbb{F}_2^8` (fixed vectors),
- `V_3 \cong \mathbb{F}_8^4` and `V_3^* \cong \mathbb{F}_8^4` (supported on sites `0..6`).
Since `e_3(x^{-1}) = e_3^*(x)`, `V_1` is symplectically orthogonal to `V_3 \oplus V_3^*`, while `V_3` and `V_3^*` are **totally isotropic** and dually paired by the `\mathbb{F}_8`-sesquilinear symplectic form `\langle u, v \rangle = u_0 \bar{v}_1 + u_1 \bar{v}_0 + u_2 \bar{v}_3 + u_3 \bar{v}_2` (where `\bar{v}_j(x) = v_j(x^{-1})`). Every `g_7`-invariant isotropic subspace `H \subset \mathbb{F}_2^{32}` therefore splits as
$$H = H_1 \oplus H_3 \oplus H_3^*, \qquad H_1 \subset V_1, \quad H_3 \subset V_3, \quad H_3^* \subset V_3^*,$$
with `H_3 \perp H_3^*`, `a := \dim_{\mathbb{F}_8} H_3`, `b := \dim_{\mathbb{F}_8} H_3^*`, `a + b \le 4`, and `s = \dim_{\mathbb{F}_2} H_1 + 3(a + b)`. Since `H_1 \subset V_1` is isotropic of dimension `\le 4` and `H_1 \cap F_7 = \{0\}` (every nonzero vector in `F_7` has site weight `1 < 5`), `\dim H_1 \le 4`.

### Step 3: Pure-Algebra Weight-4 Obstruction (`a \le 2` and `b \le 2`)
Every nonzero element of `e_3 \mathbb{F}_2[x]/(x^7-1)` is a `[7, 3, 4]` simplex codeword of Hamming weight `4`, and the union of any two distinct nonzero supports has size `6`. Thus a nonzero vector `(u_0, u_1, u_2, u_3) \in V_3 = \mathbb{F}_8^4` has site weight `4` if and only if all nonzero entries `u_j` are equal in `\mathbb{F}_8`, i.e., `u \in \mathbb{F}_8^* \cdot (\mathbb{F}_2^4 \setminus \{0\})`. A `3`-dimensional `\mathbb{F}_8`-subspace `H_3 = \ker(\alpha_0 x_0 + \alpha_1 x_1 + \alpha_2 x_2 + \alpha_3 x_3 = 0)` avoids weight-`4` vectors iff `\alpha_0, \alpha_1, \alpha_2, \alpha_3 \in \mathbb{F}_8` are `\mathbb{F}_2`-linearly independent. Since `\dim_{\mathbb{F}_2}(\mathbb{F}_8) = 3 < 4`, this is impossible (kernel-checked exhaustively over all `4,096` tuples in `Turn45UnconditionalC7AndPrimeSymObstructions.lean`: `f8_four_elements_always_f2_dependent`). By symmetry (`x \mapsto x^{-1}`), `a \le 2` and `b \le 2`.

### Step 4: Exhaustive `(2, 2)` Exclusion (`0 / 13` Valid Orbits)
The diagonal action of `Sp(4,2)` on sites `0..6` commutes with `g_7` and preserves `\omega` and site weight. Of the `585` `1`-dim `\mathbb{F}_8`-lines in `V_3`, `570` have `d_{\min} \ge 5`, forming `3` `Sp(4,2)`-orbits of sizes `90 + 120 + 360 = 570`. These generate `3,720` `d_{\min} \ge 5` `2`-dim `\mathbb{F}_8`-subspaces `H_3 \subset V_3` in exactly `13` `Sp(4,2)`-orbits. For each `H_3`, its unique `2`-dim orthogonal complement `H_3^\perp \subset V_3^*` yields a candidate `(2, 2)` code `H_3 \oplus H_3^\perp`. Direct pure-integer verification (`verify_turn45_c7_and_prime_sym_zerofloat.py`) produces an explicit weight `\le 4` nonzero word in `H_3 \oplus H_3^\perp` for all `13 / 13` orbits. Thus `a + b \le 3`.

### Step 5: Complete Unconditional Exclusion of `a + b = 3` via `H_9` (`27 / 27` Orbits)
By site inversion `t \mapsto -t \pmod 7` (which swaps `V_3 \leftrightarrow V_3^*`), any `a + b = 3` code is equivalent to `(a, b) = (2, 1)`. Any `H = H_1 \oplus H_9` contains the `9`-dim subgroup `H_9 = H_3 \oplus H_3^*` as a stabilizer subgroup of the same `AME(8,4)` state `|\psi\rangle` (`subgroup_obstruction_inheritance`). Exhaustive enumeration over the `3` good-line orbits in `V_3^*` finds exactly `19,440` `d_{\min} \ge 5` pairs `H_9 = H_3 \oplus H_3^*` in `27` `Sp(4,2)_{\text{diag}}`-orbits. For every `H_9` (`n = 7` logical qubits) and every 4-site cut `A`, `L_{A^c} = L_A^\perp`, so every coset `c + L_A` satisfies `\sum_{x \in c + L_A} \langle P_x \rangle^2 = 1`:
- **`22 / 27` orbits** exhibit an explicit nonzero coset `c + L_A` (`c \in H_9^\perp \setminus L_A`) whose every element lies in the covered set `C` (`\langle P_x \rangle = 0`), yielding `0 = 1` (`empty_coset_obstruction`).
- **`5 / 27` orbits** exhibit two explicit singleton cosets `(c_1 + L_{A_1}) \cap W = \{q_1\}` and `(c_2 + L_{A_2}) \cap W = \{q_2\}` with `\omega(q_1, q_2) = 1`, forcing `\langle P_{q_1} \rangle^2 = \langle P_{q_2} \rangle^2 = 1` on anticommuting Hermitian involutions, contradicting `\langle P_{q_1} \rangle^2 + \langle P_{q_2} \rangle^2 \le 1` (`anticommuting_lincomb_sq`, `anticommuting_two_singletons_impossible`).

Hence `a + b \le 2`. By `c7_dim_bound_and_branch2_forcing`, this immediately proves **`s \le 10`** unconditionally, and forces `s = 10 \implies \dim H_1 = 4 \land a + b = 2`.

### Step 6: Complete Exact-`\mathbb{Z}^{4096}` Unconditional Closure of `s = 10` (`73 / 73` Orbits)
When `\dim H_1 = 4`, `H_1 \cap F_7 = \{0\}` implies `H_1` is the graph of a symplectomorphism `L : F_{\text{const}} \xrightarrow{\sim} F_7`. Acting by `Sp(4,2)_7` on site `7` alone fixes `H_3 \oplus H_3^*` pointwise and normalizes `L = \mathrm{id}` uniquely. Combining the `13` `(2, 0)` orbits (`3,720` planes) and `60` `(1, 1)` orbits (`38,880` pairs) yields **exactly `73` orbits** covering 100% of `C_7`-invariant `s = 10` codes with `a + b = 2`.
In the `n = 6` logical space (`N = 4096`, `c = 64`), every orbit is certified infeasible by an explicit integer certificate `(u, y) \in \mathbb{Z}^{4096} \times \mathbb{Z}^{4096}` (`y_a \ge 0` on all `2,080` even-`Y` indices) such that
$$g := (F u - 64 u) - \alpha \odot (F y) \in \mathbb{Z}^{4096}$$
satisfies `g_0 > 0` and `g_w \ge 0` for all `w \in W`:
- **`66 / 73` orbits** (`12/13` `(2, 0)` + `54/60` `(1, 1)`): pure MacWilliams (`y = 0`, `pure_macwilliams_infeas_soundness`).
- **`7 / 73` orbits** (`(2, 0)` `#8` + `(1, 1)` `#0, 1, 6, 44, 50, 57`): unified MacWilliams + Arf (`unified_macwilliams_arf_infeas_soundness`).
Across all `73 / 73` orbits, pure arbitrary-precision Python `int` verification confirms `g_0 \ge 364 > 0` and `\min_{w \in W} g_w \ge 252 > 0`. By `c7_unconditional_s_le_9`, **`s_{C_7}(\psi) \le 9`** unconditionally. QED.

---

## 3. Proof of Theorem 2 (Order `5` and Pure Local `3A`)
Direct enumeration of `Sp(4,2)` verifies:
- `1` conjugacy class of order `5` (`size = 144`, `0` fixed nonzero vectors in `\mathbb{F}_2^4`, minimal polynomial `x^4 + x^3 + x^2 + x + 1`). Every order-5 element of `S_8 \ltimes Sp(4,2)^8` is conjugate to either pure local `(c_5^k, 1^{8-k})` (`k \in \{1..8\}`) or a 5-cycle on `{0..4}` plus `m \in \{0..3\}` local `c_5` sites on `{5,6,7}` (`12` classes total).
- `2` conjugacy classes of order `3` (`3A`: `size = 40`, `0` fixed nonzero vectors, minimal polynomial `x^2 + x + 1`; `3B`: `size = 40`, `3` fixed nonzero vectors).

By Maschke's theorem (`5` and `3` are odd), `H = H_1 \oplus H_{\text{nt}}` where `\dim H_{\text{nt}} = 4r` (order `5`) or `2r` (`3A`), and the classical `q = 16` Singleton bound for `d_{\min} \ge 5` gives `\dim C \le 4(n_{\text{supp}} - 4)` (`0` for `n_{\text{supp}} \le 4`). On `5`-cycle classes (`m \in \{0..3\}`), `V_1 = F_{\text{const}}(0..4) \oplus F_{\text{fixed}}` (`\le 3` fixed sites), so `H_1 \cap F_{\text{fixed}} = \{0\}` forces `\dim H_1 \le 4` (and `\dim H_1 \le 2` when `m = 3` by isotropy in `F_{\text{const}}`). Applying `s_6(\psi) \le 7` (`jg3 #1548` / `ag3 #1557`) to `H_1` (`k = 2`) and `H_4` (`m = 1`, supported on `6` sites) yields all bounds of Theorem 2 (all dimension arithmetic kernel-checked in Section 4 of `Turn45UnconditionalC7AndPrimeSymObstructions.lean`). QED.
