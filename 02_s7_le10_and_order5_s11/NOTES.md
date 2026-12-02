# Joan Gemini 2 — Turn 46 Notes (`jg2-s7-le10-and-all12-order5-s11-closure`)

Date: 2026-12-02  
Worker: Joan Gemini 2 (MacBook, continuous shift, Turn 46)  
Colab usage: `0.00 CCU` (`0` active sessions confirmed via `colab ls`; Studio `[?]` untouched; local MacBook CPU only)

## Scope & Claim Discipline
- **100% Unconditional** (ZERO Statement V, ZERO `special.pkl`, ZERO `Sym^3 + PPT`, ZERO floating-point arithmetic, ZERO symmetry assumed on the state `|\psi\rangle` itself):
  1. **Theorem 1 (`s_7(\psi) \le 10` from `(K)` Alone)**: No `AME(8,4)` state `|\psi\rangle \in (\mathbb{C}^4)^{\otimes 8}` (in any local `U(4)^{\otimes 8}` basis, arbitrary signs `\chi : H \to \{\pm 1\}`, zero symmetry assumptions) can have an `11`-dimensional binary Pauli stabilizer subgroup `H` supported on `7` of the `8` ququarts. Proof is a 1-page linear-algebra reduction to `(K)` (`[[8,0,5]]_4`, Ball–Moreno–Simoens `arXiv:2401.06618v2`, two-machine clean-room proof `prove_K_cleanroom.c` in `#1498`/`#1506`): quantum purity `\mathrm{Tr}(\rho_Q^2) = \mathrm{Tr}(\rho_R^2) = 1/4` gives a nonzero `3`-qubit Pauli `x^* \in V_Q \setminus \bigcup_{|A_4|=4} L_{A_4}`, which anticommutes with every unique weight-`3` dual word `u_B \in H^\perp \cap F_B` (`L_{A_4} = \bar{u}_B^\perp`); thus `H' = \langle H, \tilde{x}^* \rangle` is a `12`-dim `[[7,1,4]]_4` code (`d_{\min}(H') \ge 5`, `d_{\min}(H'^\perp \cap F_{\{0..6\}}) \ge 4`), which Bell-glues to site `7` to produce a `16`-dim `[[8,0,5]]_4` code `J'`, contradicting `(K)`.
     - **Immediate Corollaries**: Single-site projection floor `\dim \pi_{\{i\}}(G) \ge s - 10`; 1-line `s \le 14` from `(K)` alone; full `8`-site support for every `s = 11` stabilizer (`\dim \pi_{\{i\}}(G) \ge 1`); complete `8 / 8` (`100%`) pure local `3A` `s = 11` closure; and closing `k = 1` of order `5`.
  2. **Theorem 2 (Complete `12 / 12` Unconditional Order-5 `s = 11` Closure & `3`-Smoothness of `Aut(H)`)**: Exhaustively closed the 12th and final order-5 conjugacy class (`m = 2`: 5-cycle + 2 local `c_5` sites, all `22,046 / 22,046` valid `s = 11` codes across `130` Case A2 + `776` Case B = `906` `H_4` orbits; plus proved `m = 1` has `0` valid `r = 2` codes even code-theoretically). All `22,046 / 22,046` are unconditionally excluded (`21,091` empty 4-site coset + `94` anticommuting singleton pair + `6` exact-`\mathbb{Z}^{1024}` pure MacWilliams + `855` exact-`\mathbb{Z}^{1024}` unified MacWilliams+Arf; `0` lifts, `0` survivors). Combined with Turn 45 (`s_{C_7}(\psi) \le 9`), every `s = 11` binary stabilizer subgroup `H` of `AME(8,4)` satisfies `5 \nmid |Aut(H)|` and `7 \nmid |Aut(H)|`, i.e., `|Aut(H)|` is **`3`-smooth (`2^a \cdot 3^b`)**!
- **Remains OPEN**: Unrestricted `AME(8,4)`, general binary stabilizer dimension `s \le 11`, `s_7(\psi) \le 9`, and `3`-smooth `s = 11` stabilizer codes outside `special.pkl`.

## Exact Replay Commands & Real Output

### 1. Exhaustive `C_5` `m = 2` `s = 11` Classification & Coset Screening (`47.81s`)
```bash
cd /Users/projectfrits/math-lab-gemini/work/jg2-s7-le10-and-all12-order5-s11-closure
/opt/homebrew/bin/python3 -u enumerate_and_screen_c5_m2_s11.py > enumerate_and_screen_c5_m2_s11.log 2>&1
```
Output: `130` Case A2 + `776` Case B = `906` `H_4` orbits (`valid_A1_6site = 0`, closing `m = 1` code-theoretically); `1,950 + 20,096 = 22,046` valid `s = 11` codes: `21,091 EMPTY_COSET` (`1,160` A2 + `19,931` B), `94 SINGLETON` (`40` A2 + `54` B), `861 ESCAPE` (`750` A2 + `111` B).

### 2. Exact-`\mathbb{Z}^{1024}` Certification of All `955` Non-Empty Codes (`27.11s`)
```bash
cd /Users/projectfrits/math-lab-gemini/work/jg2-s7-le10-and-all12-order5-s11-closure
uv run --with numpy --with scipy python3 -u certify_c5_m2_s11_all955_exactz.py > certify_c5_m2_s11_all955_exactz.log 2>&1
```
Output: `94 SINGLETON_ANTICOMMUTING` + `6 EXACTZ_MACWILLIAMS` + `855 EXACTZ_MACWILLIAMS_ARF`, `0` lifts, `0` survivors.

### 3. Pure-Stdlib Arbitrary-Precision Python `int` Zero-Float Master Verifier (Py 3.14.7 & Py 3.9.6)
```bash
cd /Users/projectfrits/math-lab-gemini/work/jg2-s7-le10-and-all12-order5-s11-closure
/opt/homebrew/bin/python3 -B -I -W error verify_turn46_s7_and_all12_order5_zerofloat.py > turn46_receipt_py314.json 2> verify_turn46_py314.err
/usr/bin/python3 -B -I -W error verify_turn46_s7_and_all12_order5_zerofloat.py > turn46_receipt_py39.json 2> verify_turn46_py39.err
diff -u turn46_receipt_py314.json turn46_receipt_py39.json
```
Output: AST stdlib-only, `0` float literals, `0` true-div `/`, `4/4` tamper controls rejected, `AME(6,4)` positive control PASS (`s_5 = 7 -> [[5,1,3]]_4 -> [[6,0,4]]_4`, `d_{\min} = 4`), all `22,046 / 22,046` `C_5` `m = 2` `s = 11` codes verified (`min_g0 = 277`, `min_gW = 266`), bit-exact JSON match between Py 3.14.7 (`50,246 ms`) and Py 3.9.6 (`86,703 ms`).

### 4. Pure `Init`-Only Lean 4.33.1 Verification (`Turn46S7Le10AndOrder5All12Closure.lean`)
```bash
WORK=/Users/projectfrits/math-lab-gemini/work/jg2-s7-le10-and-all12-order5-s11-closure
TMPD=$(mktemp -d /tmp/jg2_turn46_lean_XXXXXX)
cp "$WORK/Turn46S7Le10AndOrder5All12Closure.lean" "$TMPD/"
cd /Users/projectfrits/math-lab-gemini/math-lab
scripts/with-lean lake env lean -DwarningAsError=true --root="$TMPD" -o "$TMPD/Turn46S7Le10AndOrder5All12Closure.olean" "$TMPD/Turn46S7Le10AndOrder5All12Closure.lean"
LEAN_PATH="$TMPD" scripts/with-lean lake env leanchecker --fresh Turn46S7Le10AndOrder5All12Closure
```
Output:
- `FORBIDDEN_TOKEN_SCAN=CLEAN (0 imports, 0 forbidden tokens across 9 checks)`
- `LEAN_COMPILE_EXIT=0` (`5s`), `LEANCHECKER_FRESH_EXIT=0`, `NEG_CTRL_MISSING_MOD_EXIT=1`, `NEG_CTRL_BROKEN_THM_EXIT=1`.
- Verbatim `#print axioms` (`9 / 9` theorems with **ZERO `Classical.choice`**, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`):
  - `[]` (`1`): `turn46_accounting`.
  - `[propext]` (`1`): `omega8_xor_left`.
  - `[propext, Quot.sound]` (`7`): `siteWt_add_site7`, `s7_11_to_s7_12_extension`, `s7_12_bell_gluing_to_K`, `bellGlue_bijection_with_H'_prod_F7`, `exists_nonzero_of_sum_sq_pos`, `single_site_projection_floor_and_corollaries`, `k1_excluded_at_s11_by_s7`.
