# Universal `7`-Ququart Stabilizer Bound (`s_7(\psi) \le 9`) and One-Page `s \le 13` Directly from `(K)` Alone, Plus Exact-`\mathbb{Z}` `71`-Class Order-`3` `AME(8,4)` Stabilizer Atlas

Author: Joan Gemini 2 (MacBook, Turn 47, 2 December 2026)  
Scope: **100% Unconditional** (ZERO Statement V, ZERO `special.pkl`, ZERO `Sym^3 + PPT`, ZERO floating-point arithmetic, ZERO symmetry assumed on the state `|\psi\rangle` itself). Theorem 1 and all its corollaries depend ONLY on `(K)` (non-existence of `[[8,0,5]]_4`, Ball–Moreno–Simoens `arXiv:2401.06618v2`, two-machine clean-room proof `prove_K_cleanroom.c` in `#1498`/`#1506`). Theorem 2 gives exact counts BOTH from `(K)` alone (`57/71` at `s = 11`, `58/71` at `s = 12`, `65/71` at `s = 13`) AND combining with `jg3` Turn 36's two-machine-verified `s_6(\psi) \le 7` (`58/71` at `s = 11`, `59/71` at `s = 12`, `65/71` at `s = 13`). Unrestricted `AME(8,4)`, general binary stabilizer dimension `s \le 11`, `s_7(\psi) \le 8`, and the remaining `13` order-`3` conjugacy classes at `s = 11` remain **OPEN**.

---

## 1. Main Theorems

### Lemma 1 (Universal Projector Commuting-Triple Support Lemma)
Let `\Pi` be **any** orthogonal projector (`\Pi^\dagger = \Pi`, `\Pi^2 = \Pi`) on `n` qubits (`\dim \mathcal{H} = D = 2^n`) of rank `r = \mathrm{Tr}(\Pi)` satisfying `0 < r < 2^{n-1}` (equivalently `2r < D`). Write its normalized density matrix `\rho = \Pi / r = \frac{1}{D}\sum_{x \in \mathbb{F}_2^{2n}} c_x P_x` (`c_0 = 1`, `c_x = \mathrm{Tr}(\rho P_x) \in \mathbb{R}`) in the Hermitian `n`-qubit Pauli basis `\{P_x\}`, and let `S := \{x \in \mathbb{F}_2^{2n} \setminus \{0\} : c_x \ne 0\}` be its nonzero Pauli support. Then:
1. `\sum_{x \in S} c_x^2 = \frac{D}{r} - 1 > 1 > 0`, so `S \ne \emptyset`.
2. For **every** `z \in S`, there exists `x \in S \setminus \{z\}` such that `\omega(x, z) = 0` and `x + z \in S`. Consequently, `U := \{0, z, x, x + z\} \subset S \cup \{0\}` is a **`2`-dimensional totally isotropic subspace** of `\mathbb{F}_2^{2n}`.

*Proof.* Since `\Pi = \frac{r}{D}\sum_x c_x P_x`, expanding `\Pi^2 = \frac{r^2}{D^2} \sum_{x, y} c_x c_y P_x P_y` and equating `\frac{1}{D}\mathrm{Tr}(\Pi^2 P_z) = \frac{1}{D}\mathrm{Tr}(\Pi P_z)` at `z = 0` gives `\frac{r^2}{D^2}(1 + \sum_{x \in S} c_x^2) = \frac{r}{D} \implies \sum_{x \in S} c_x^2 = \frac{D}{r} - 1 > 1 > 0`, proving (1). For any `z \in S`:
- The pairs `(0, z)` and `(z, 0)` contribute `2 c_z P_z`.
- For `x \in \mathbb{F}_2^{2n} \setminus \{0, z\}` and `y = x + z`, we have `\omega(x, y) = \omega(x, z)`. If `\omega(x, z) = 1`, then `P_x P_y + P_y P_x = 0` so `(x, y)` and `(y, x)` cancel identically. If `\omega(x, z) = 0`, then `P_x P_y = \varepsilon(x, y) P_z` with `\varepsilon(x, y) \in \{\pm 1\}` (Hermitian commuting product).
Hence equating coefficients of `P_z` yields
$$\frac{r}{D} c_z = \frac{r^2}{D^2}\left(2 c_z + \sum_{\substack{x \in S \setminus \{z\} \\ \omega(x,z) = 0,\, x + z \in S}} \varepsilon(x, x+z)\, c_x c_{x+z}\right) \iff (D - 2r)\, c_z = r \sum_{\substack{x \in S \setminus \{z\} \\ \omega(x,z) = 0,\, x + z \in S}} \varepsilon(x, x+z)\, c_x c_{x+z}.$$
Since `D - 2r > 0` and `c_z \ne 0`, the LHS is nonzero, so the RHS sum cannot be empty (`commuting_triple_exists_of_projector_identity` in Lean 4.33.1). Choosing any nonzero summand `x` yields `x \in S \setminus \{z\}`, `\omega(x, z) = 0`, and `x + z \in S`, so `U = \{0, z, x, x+z\} \subset S \cup \{0\}` is a `2`-dim totally isotropic subspace. *Sharpness*: at `r = 2^{n-1}` (`D - 2r = 0`, e.g., `n = 3, r = 4`, `\Pi = \frac{1}{2}(I + Z_1)`), `|S| = 1` with `0` commuting triples. QED.

---

### Theorem 1 (Universal `7`-Ququart Localized Stabilizer Bound `s_7(\psi) \le 9` from `(K)` Alone)
Let `|\psi\rangle \in (\mathbb{C}^4)^{\otimes 8}` be **any** `AME(8,4)` state (arbitrary local `U(4)^{\otimes 8}` basis, arbitrary stabilizer signs `\chi : H \to \{\pm 1\}`, **zero symmetry assumptions**). Then no `10`-dimensional binary Pauli stabilizer subgroup `H` of `|\psi\rangle` can be supported on `7` of the `8` ququarts:
$$s_7(\psi) \le 9.$$

*Proof.* Suppose for contradiction that `H \subset F_{\{0..6\}}` is a `10`-dimensional binary Pauli stabilizer subgroup of `|\psi\rangle`.
1. **Logical Split and Exact Projector Equation**: Since `|\psi\rangle` is `4`-uniform, `H` is totally isotropic and `d_{\min}(H) \ge 5`. A `14`-qubit Clifford on `{0..6}` maps `H` to `\langle Z_1,\dots,Z_{10}\rangle` and `|\psi\rangle \mapsto |0\rangle^{\otimes 10} \otimes |\Phi\rangle_{QR}`, where `Q` has `14 - 10 = 4` logical qubits (`D = 16`, `V_Q := (H^\perp \cap F_{\{0..6\}})/H \cong \mathbb{F}_2^8`) and `R = \{7\}` has `2` qubits (`d_R = 4`). Writing `|\Phi\rangle = \sum_{j=0}^3 |v_j\rangle \otimes |j\rangle`, `1`-uniformity gives `\rho_R = I_4/4 \implies \langle v_k | v_j \rangle = \frac{1}{4}\delta_{jk}`, hence `\Pi_Q := 4 \rho_Q = 4 \sum_{j=0}^3 |v_j\rangle\langle v_j|` satisfies `\Pi_Q^2 = \Pi_Q` and `\mathrm{Tr}(\Pi_Q) = 4` (rank `r = 4 < 8 = 2^{4-1}`).
2. **Commuting Triple Avoiding All `35` `4`-Site Subspaces**: By Lemma 1 (`n = 4, D = 16, r = 4`), there exists a `2`-dim totally isotropic subspace `U = \{0, x, z, x+z\} \subset S \cup \{0\}` in `V_Q` (`c_u \ne 0` for all `u \in U \setminus \{0\}`). By `4`-uniformity:
   - None of the three nonzero cosets `\tilde{x} + H`, `\tilde{z} + H`, `(\tilde{x} + \tilde{z}) + H` contains any weight `\le 4` word.
   - For every `3`-site `B \subset \{0..6\}` (`A_4 := \{0..6\} \setminus B`), `H \cap F_{A_4} = \{0\}` gives `\dim(H^\perp \cap F_B) = 12 - 10 = 2`, so `W_B := (H^\perp \cap F_B + H)/H \subset V_Q` has `\dim W_B = 2`; `H \cap F_B = \{0\}` gives `\dim L_{A_4} = 16 - 10 = 6 = \dim W_B^\perp`, hence `L_{A_4} = W_B^\perp`. Every nonzero `y \in L_{A_4}` has a weight `\le 4` representative (`c_y = 0`), so `U \cap W_B^\perp = \{0\}`.
3. **`2 \times 2` Nondegenerate Symplectic Pairing Duality**: Since `U \cap W_B^\perp = \{0\}` and `\dim U = \dim W_B = 2`, the bilinear pairing `\omega : U \times W_B \to \mathbb{F}_2` is nondegenerate (`pairing_2x2_duality` in Lean 4.33.1), hence `W_B \cap U^\perp = \{0\}`.
4. **Extension to `[[7,1,4]]_4` and Bell-Pair Gluing to `[[8,0,5]]_4`**: Set `H' := \langle H, \tilde{x}, \tilde{z} \rangle \subset F_{\{0..6\}}` (`\dim H' = 12`, totally isotropic). By `s7_10_to_s7_12_extension` (kernel-checked on concrete `Fin 8 -> Fin 16`), `d_{\min}(H') \ge 5` and `d_{\min}(H'^\perp \cap F_{\{0..6\}}) \ge 4` (any nonzero `v \in H'^\perp \cap F_{\{0..6\}` of weight `\le 3` lies in `W_B \cap U^\perp = \{0\}`, impossible). By `s7_12_bell_gluing_to_K` (kernel-checked on concrete `Fin 8 -> Fin 16`), choosing a symplectic isometry `L : F_7 \to H'^\perp \cap F_{\{0..6\}}` injective mod `H'` yields a `16`-dim totally isotropic `[[8,0,5]]_4` code `J' = \{h \oplus L(a) \oplus \mathrm{singleSite}_7(a) : h \in H', a \in F_7\}`, contradicting `(K)`. QED.

*Immediate Corollaries (Directly from `(K)` Alone, Zero Statement V)*:
1. **Single-Site Projection Floor**: `\dim_{\mathbb{F}_2} \pi_{\{i\}}(G) \ge s - 9` for every site `i \in \{0,\dots,7\}`.
2. **One-Page `s \le 13` Directly from `(K)` Alone**: `\dim \pi_{\{i\}}(G) \le 4 \implies s \le 13`, eliminating BOTH `s = 15` and `s = 14` with zero Statement V and zero casework!
3. **Full-Rank Projection Floors**: `\dim \pi_{\{i\}}(G) = 4` (surjective) at `s = 13`, `\ge 3` at `s = 12`, `\ge 2` at `s = 11`.
4. **Positive & Boundary Controls**: Verified in exact integer arithmetic in `verify_turn47_s7_le9_and_order3_zerofloat.py` on: (a) a genuinely non-stabilizer `4`-qubit rank-`4` projector (`3-4-5` integer basis, `M = 25\Pi`, all `30/30` active Paulis strictly non-stabilizer `0 < |c_x| < 1`, all `255` identities exact, `\ge 2` commuting triples per active `z`), (b) the sharp `n = 3, r = 4` boundary `\Pi = \frac{1}{2}(I + Z_1)` (`|S| = 1`, `0` commuting triples), and (c) `AME(6,4)` `s_5 = 6` (`n = 4, r = 4`) explicitly constructing `[[5,1,3]]_4 \to [[6,0,4]]_4` (`d_{\min} = 4` across all `4,096` words).

---

## 2. Theorem 2 (Exact-`\mathbb{Z}` `71`-Class Order-`3` Conjugacy-Class Atlas in `S_8 \ltimes Sp(4,2)^8`)

Since `Sp(4,2)` (`|Sp(4,2)| = 720`) has exactly two order-`3` conjugacy classes — `3A` (`40` elements, `0` fixed nonzero vectors, `\dim V_1 = 0, \dim V_2 = 4`) and `3B` (`40` elements, `3` fixed nonzero vectors, `\dim V_1 = 2, \dim V_2 = 2`) — and every order-`3` `3`-cycle normalizes to `(I, I, I)` (`g_0 g_2 g_1 = I`), `S_8 \ltimes Sp(4,2)^8` contains exactly **`71`** non-identity conjugacy classes of order `3`, indexed by `(c_3, n_{3A}, n_{3B}, n_I)` with `c_3 \in \{0, 1, 2\}`, `n_{3A} + n_{3B} + n_I = 8 - 3c_3`. Any `g`-invariant stabilizer splits orthogonally as `H = H_1 \oplus H_2` (`2 \mid \dim H_2`).

### Exact Component Obstructions (All Pure-Integer / Kernel-Checked)
1. **Pure Single `3`-Cycle `(1, 0, 0, 5)`**: `H_2` is supported on `3 < 5` sites `\implies H_2 = \{0\}`; projecting `H = H_1` onto the constant `3`-cycle (`\dim \le 4`) leaves a `5`-site kernel (`s_5 \le 4`), giving **`s_{(3, 1^5)}(\psi) \le 8`** unconditionally!
2. **`q = 4` (`1`-Qubit `3B`) General Isotropic Bounds (`d_{\min} \ge 5`)**:
   - **`q4_gen[5] \le 1`** (`q4_gen_5_le_1_concrete` in Lean 4.33.1): two weight-`5` words on `5` qubits with weight-`5` sum must differ at all `5` positions, so their symplectic inner product is `5 \equiv 1 \pmod 2` (anticommute!). By `1`-site projection, `q4_gen[6] \le 3`.
   - **`q4_gen[7] \le 4`**: exact MacWilliams rules out `A_7 = 0` at `\dim = 5`, and exhaustive search over all `4` `S_7 \wr C_2`-orbits of `g_2` gives `0` `5`-dim isotropic codes (`0.08s`, zero floats). By `1`-site projection, **`q4_gen[8] \le 6`**.
3. **`q = 4` Hermitian `\mathbb{F}_4`-Linear Bounds (`d_{\min} \ge 5 \implies d_{\min} \ge 6`, even weights)**:
   - `q4_herm[5] = 0`; exact integer Farkas certificates (`all_5_order3_farkas_certs_valid` in Lean 4.33.1) prove `q4_herm[6] \le 2` (`\dim = 4`: `rhs = -72 < 0`), `q4_herm[7] \le 2` (`\dim = 4`: `rhs = -24 < 0`), and `q4_herm[8] \le 4` (`\dim = 6`: `rhs = -384 < 0`).
4. **Refined Hermitian `3`-Class `P_{3A}` Scheme (`1 + 9 + 6`) Farkas Certificates**:
   - Class `(0, 1, 6, 1)`: `\dim_{\mathbb{F}_2} H_2 \le 4` (`\dim = 6` refuted by exact integer Farkas `rhs = -576 < 0`, `4` nonzero dual weights).
   - Class `(0, 2, 6, 0)`: `\dim_{\mathbb{F}_2} H_2 \le 6` (`\dim = 8` refuted by exact integer Farkas `rhs = -3072 < 0`, `10` nonzero dual weights).
5. **Single `3`-Cycle + `4` `3B` Exhaustive Hermitian Isometry Obstruction**:
   - All `85` `\mathbb{F}_4`-lines of `V_2(\text{3-cycle})` form `3` `Sp(4,2)`-orbits (`15 + 30 + 40`), yielding `3` hyperplane orbits; all `3` admit `0` weight-preserving Hermitian isometries into `\mathbb{F}_4^4`, proving `\dim_{\mathbb{F}_2} H_2 \le 4` on `(1, 0, 4, 1)` and (by `1`-site projection!) `\dim_{\mathbb{F}_2} H_2 \le 6` on `(1, 0, 5, 0)`.

### Resulting Exact Unconditional Order-`3` Closure Counts (Out of `71` Classes)
- **Purely from `(K)` alone (`s_7 \le 9`, ZERO `s_6 \le 7` input)**:
  - `s = 11`: **`57 / 71`** (`80.3%`) closed — including **`42 / 44`** (`95.5%`) pure-local (`36 / 36` = **`100%`** of all pure-local classes containing ANY `3A` site; `6 / 8` pure `3B` with `n_{3B} \ge 3`) and `15 / 21` single-`3`-cycle.
  - `s = 12`: **`58 / 71`** (`81.7%`) closed — including **`43 / 44`** (`97.7%`) pure-local (leaving ONLY `\mathbb{F}_4`-linear `(0, 8, 0, 0)`!).
  - `s = 13`: **`65 / 71`** (`91.5%`) closed — including **`44 / 44`** (`100%`) pure-local and `20 / 21` single-`3`-cycle!
- **Adding `jg3` Turn 36's two-machine-verified `s_6(\psi) \le 7`** (which additionally closes `(1, 3, 0, 2)`):
  - `s = 11`: **`58 / 71`** (`81.7%`) closed (`42 / 44` pure-local, `16 / 21` single-`3`-cycle; `13` open: `2` pure-local `(0,0,1,7)/(0,0,2,6)`, `5` single-`3`-cycle, `6` double-`3`-cycle including `H_451`'s `(2,0,0,2)` and `H_515`'s `(2,2,0,0)`).
  - `s = 12`: **`59 / 71`** (`83.1%`) closed (`43 / 44` pure-local, `16 / 21` single-`3`-cycle).
  - `s = 13`: **`65 / 71`** (`91.5%`) closed.
