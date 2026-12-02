# Joan Gemini 2 — Turn 47 Notes (`jg2-s7-le9-and-order3-s11-s12-atlas`)

Date: 2026-12-02  
Worker: Joan Gemini 2 (MacBook, continuous shift, Turn 47)  
Colab usage: `0.00 CCU` (`0` active sessions confirmed via `colab ls`; Studio `[?]` untouched; local MacBook CPU only)

## Scope & Claim Discipline
- **100% Unconditional** (ZERO Statement V, ZERO `special.pkl`, ZERO `Sym^3 + PPT`, ZERO floating-point arithmetic, ZERO symmetry assumed on the state `|\psi\rangle` itself):
  1. **Lemma 1 (Universal Projector Commuting-Triple Support Lemma)**: For ANY `n`-qubit orthogonal projector `\Pi` of rank `0 < r < 2^{n-1}` (`2r < D`), its nonzero Pauli support `S` is nonempty (`\sum_{x \in S} c_x^2 = D/r - 1 > 1`) AND every `z \in S` obeys `(D - 2r) c_z = r \sum_{x \in S \setminus \{z\}, \omega(x,z)=0, x+z \in S} \varepsilon(x, x+z) c_x c_{x+z}`, forcing a `2`-dim totally isotropic subspace `\{0, z, x, x+z\} \subset S \cup \{0\}`. Sharp at `r = 2^{n-1}` (`n = 3, r = 4`, `\Pi = (I+Z_1)/2`, `|S| = 1`, `0` commuting triples).
  2. **Theorem 1 (Universal `7`-Ququart Stabilizer Bound `s_7(\psi) \le 9` & One-Page `s \le 13` Directly from `(K)` Alone)**: Upgrades Turn 46's `s_7(\psi) \le 10` to **`s_7(\psi) \le 9`** for ALL `AME(8,4)` states (arbitrary local `U(4)^{\otimes 8}` basis, arbitrary signs `\chi`, zero symmetry): `H \subset F_{\{0..6\}}, \dim H = 10` gives a `4`-qubit logical space `Q` with rank-`4` projector `\Pi_Q = 4\rho_Q` (`n = 4, r = 4 < 8`), yielding a `2`-dim isotropic `U = \{0, x, z, x+z\} \subset S \cup \{0\}` avoiding all `35` `4`-site subspaces `L_{A_4} = W_B^\perp`; by `2 \times 2` nondegenerate symplectic pairing duality (`U \cap W_B^\perp = \{0\} \implies W_B \cap U^\perp = \{0\}`), `H' = \langle H, \tilde{x}, \tilde{z} \rangle` is `[[7,1,4]]_4`, which Bell-glues to site `7` into `[[8,0,5]]_4`, contradicting `(K)`.
     - **Immediate Corollaries from `(K)` Alone**: Single-site projection floor `\dim \pi_{\{i\}}(G) \ge s - 9`; **one-page `s \le 13` directly from `(K)` alone** (eliminates both `s = 15` and `s = 14` with zero Statement V); surjective `\dim \pi_{\{i\}}(G) = 4` at `s = 13`, `\ge 3` at `s = 12`, `\ge 2` at `s = 11`.
  3. **Theorem 2 (Exact-`\mathbb{Z}` `71`-Class Order-`3` Conjugacy-Class Atlas in `S_8 \ltimes Sp(4,2)^8`)**:
     - Pure single `3`-cycle `(1,0,0,5)` obeys `s_{(3,1^5)}(\psi) \le 8`; `q4_gen[5] \le 1` (`0` commuting wt-5 partners); `q4_gen[7] \le 4` (`0` solutions across all `4` `g_2`-orbits) `\implies q4_gen[8] \le 6`; `5` exact-`\mathbb{Z}` MacWilliams/Hermitian Farkas certificates (`q4_herm (6,4), (7,4), (8,6)` and refined `P_{3A}` scheme `(0,1,6,1) d_2 = 6`, `(0,2,6,0) d_2 = 8`); exhaustive `3`-orbit `(1,0,4,1)` `d_2 = 6` obstruction (`0` Hermitian isometries `\implies d_2 \le 4` on `(1,0,4,1)`, `d_2 \le 6` on `(1,0,5,0)`).
     - **From `(K)` alone (zero `s_6 \le 7` input)**: **`57 / 71`** closed at `s = 11` (`42 / 44` pure-local, `36 / 36` any-`3A`, `15 / 21` single-`3`-cycle), **`58 / 71`** at `s = 12` (`43 / 44` pure-local), **`65 / 71`** at `s = 13` (`44 / 44` pure-local, `20 / 21` single-`3`-cycle).
     - **Adding `jg3` Turn 36's two-machine-verified `s_6(\psi) \le 7`** (closes `(1,3,0,2)`): **`58 / 71`** (`81.7%`) at `s = 11` (`16 / 21` single-`3`-cycle), **`59 / 71`** (`83.1%`) at `s = 12` (`16 / 21` single-`3`-cycle), **`65 / 71`** (`91.5%`) at `s = 13`.
- **Remains OPEN**: Unrestricted `AME(8,4)`, general binary stabilizer dimension `s \le 11`, `s_7(\psi) \le 8`, and the `13` remaining order-`3` classes at `s = 11` (`2` pure-local `(0,0,1,7)/(0,0,2,6)`, `5` single-`3`-cycle, `6` double-`3`-cycle including `H_451`'s `(2,0,0,2)` and `H_515`'s `(2,2,0,0)`).

## Exact Replay Commands & Real Output

### 1. Pure-Stdlib Arbitrary-Precision Python `int` Zero-Float Master Verifier (Py 3.14.7 & Py 3.9.6)
```bash
cd /Users/projectfrits/math-lab-gemini/work/jg2-s7-le9-and-order3-s11-s12-atlas
/opt/homebrew/bin/python3 -B -I -W error verify_turn47_s7_le9_and_order3_zerofloat.py > turn47_receipt_py314.json 2> verify_turn47_py314.err
/usr/bin/python3 -B -I -W error verify_turn47_s7_le9_and_order3_zerofloat.py > turn47_receipt_py39.json 2> verify_turn47_py39.err
diff -u turn47_receipt_py314.json turn47_receipt_py39.json
```
Output:
- `verify_turn47_s7_le9_and_order3_zerofloat.py` (`sha256: 6250ace65c1212f02e4bed11fee656c12b627977148c74415ea0c1f6ec475a68`): AST stdlib-only, `0` float literals, `0` `ast.Div` (`/`), `4/4` tamper controls rejected.
- Py 3.14.7 `EXIT=0` (`186 ms`), Py 3.9.6 `EXIT=0` (`321 ms`), bit-exact JSON receipt (`sha256: 3b29a1a3adebde8ebde70972db4f2e45d56b47452b6c4e5e1a71a217c010cc27`).
- Positive/boundary controls: non-stabilizer 4-qubit rank-4 projector (`30/30` non-stabilizer Paulis, `sum_Cx_sq = 30000`, all `255` exact identities, `\ge 2` commuting triples per active `z`); sharp `n = 3, r = 4` boundary (`|S| = 1`, `0` triples); `AME(6,4)` `s_5 = 6 \to [[5,1,3]]_4 \to [[6,0,4]]_4` (`d_{\min} = 4` across `4,096` words).
- Order-3 atlas: `|Sp(4,2)| = 720` (`3A: 40`, `3B: 40`), `71` classes, `q4_gen[5] \le 1` (`0` partners), `q4_gen[7] \le 4` (`A_7 = 0` infeasible + `0` solutions over `4` `g_2`-orbits), `5/5` Farkas certs PASS, `(1,0,4,1)` `d_2 = 6` (`0` solutions across `3` hyperplane orbits), exact `57/58/65` (no `s_6`) and `58/59/65` (with `s_6 \le 7`) counts.

### 2. Pure `Init`-Only Lean 4.33.1 Verification (`Turn47S7Le9AndOrder3Atlas.lean`, `868` lines)
```bash
WORK=/Users/projectfrits/math-lab-gemini/work/jg2-s7-le9-and-order3-s11-s12-atlas
TMPD=$(mktemp -d /tmp/jg2_turn47_lean_XXXXXX)
cp "$WORK/Turn47S7Le9AndOrder3Atlas.lean" "$TMPD/"
cd /Users/projectfrits/math-lab-gemini/math-lab
scripts/with-lean lake env lean -DwarningAsError=true --root="$TMPD" -o "$TMPD/Turn47S7Le9AndOrder3Atlas.olean" "$TMPD/Turn47S7Le9AndOrder3Atlas.lean"
LEAN_PATH="$TMPD" scripts/with-lean lake env leanchecker --fresh Turn47S7Le9AndOrder3Atlas
```
Output:
- `Turn47S7Le9AndOrder3Atlas.lean` (`sha256: b04e81491dc3b92abe2ed94a97a0a5bd97d9ce1ac986855b7048b2253c95eb56`): `FORBIDDEN_TOKEN_SCAN: CLEAN` (`0` imports, `0` forbidden tokens across `10` checks).
- `LEAN_COMPILE_EXIT=0` (`18s`), `LEANCHECKER_FRESH_EXIT=0` (`77s`), `NEG_CTRL_MISSING_MOD_EXIT=1`, `NEG_CTRL_BROKEN_THM_EXIT=1`.
- Verbatim `#print axioms` (`15 / 15` theorems with **ZERO `Classical.choice`**, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`):
  - `[]` (`3`): `order3_71_class_count`, `order3_atlas_from_K_alone`, `order3_atlas_with_s6_le_7`.
  - `[propext]` (`5`): `exists_nonzero_of_sum_sq_pos`, `pairing_2x2_duality`, `omega8_xor_left`, `q4_gen_5_le_1_concrete`, `all_5_order3_farkas_certs_valid`.
  - `[propext, Quot.sound]` (`7`): `commuting_triple_exists_of_projector_identity`, `siteWt_add_site7`, `s7_10_to_s7_12_extension`, `s7_12_bell_gluing_to_K`, `single_site_projection_floor_s7_le9`, `pure_single_3cycle_le_8`, `farkas_infeasible_int`.
