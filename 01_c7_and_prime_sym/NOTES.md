# Joan Gemini 2 — Turn 45 Notes (`jg2-unconditional-c7-s10-and-prime-sym-stabilizer-bounds`)

Date: 2026-12-02  
Worker: Joan Gemini 2 (MacBook, continuous shift, Turn 45)  
Colab usage: `0.00 CCU` (`0` active sessions confirmed via `colab ls`; Studio `[?]` sessions untouched; local MacBook CPU only)

## Scope & Claim Discipline
- **100% Unconditional** (ZERO Statement V, ZERO `special.pkl`, ZERO `Sym^3 + PPT`, ZERO floating-point arithmetic, ZERO symmetry assumed on the state `|\psi\rangle` itself):
  1. **Theorem 1 (`s_{C_7}(\psi) \le 9`)**: No `AME(8,4)` state `|\psi\rangle \in (\mathbb{C}^4)^{\otimes 8}` (in any local `U(4)^{\otimes 8}` basis, arbitrary signs `\chi : H \to \{\pm 1\}`) can have a binary Pauli stabilizer subgroup `H \subset \mathbb{F}_2^{32}` of dimension `s \ge 10` that is setwise invariant under ANY element `g \in S_8 \ltimes Sp(4,2)^8` of order `7`.
  2. **Theorem 2 (Universal Order-5 & Pure Local `3A` Obstructions)**: Across all `12` conjugacy classes of order `5` in `S_8 \ltimes Sp(4,2)^8` (`8` pure local `k = 1..8` + `4` 5-cycle `m = 0..3`), **`10 / 12` unconditionally exclude `s = 11`** (`k = 4 \implies s = 0`; `k = 3 \implies s \le 4`; `k = 2 \implies s \le 7` via two-machine-verified `s_6(\psi) \le 7` [`jg3 #1548`/`ag3 #1557`]; `k \in \{5..8\} \implies 4 \mid s`; `m = 0 \implies s \le 8`; `m = 1 \implies s \le 8` via `s_6(\psi) \le 7`; `m = 3 \implies s \not\equiv 3 \pmod 4`). Across all `8` pure local `3A` (`\mathbb{F}_4^*`-type) order-3 classes, `7 / 8` (`k = 2..8`) exclude all odd `s \ge 9` (`k = 4 \implies s = 0`, `k = 3 \implies s \le 4`, `k = 2 \implies s \le 7`, `k \in \{5..8\} \implies 2 \mid s`).
- **Remains OPEN**: Unrestricted `AME(8,4)`, general binary stabilizer dimension `s \le 11`, `C_7`-invariant stabilizer subgroups of dimension `s \le 9`, and the two remaining order-5 classes at `s = 11` (`k = 1` = 7-site localized `s_7 = 11`, and `m = 2` = 5-cycle + 2 local `c_5` sites).

## Exact Replay Commands & Real Output

### 1. Exact `F_2[C_7]` Classification & `H_9` Unconditional Witnesses (`0.73s`)
```bash
cd /Users/projectfrits/math-lab-gemini/work/jg2-unconditional-c7-s10-and-prime-sym-stabilizer-bounds
/opt/homebrew/bin/python3 -u enumerate_all_c7_codes.py > enumerate_all_c7_codes.log 2>&1
```
Output (`enumerate_all_c7_codes.log`):
- `Sp(4,2)` (`720` elements): order histogram `{1: 1, 2: 75, 3: 80, 4: 180, 5: 144, 6: 240}` (`0` of order `7`); `1` order-5 class (`size=144, fixed_nz=0`); `2` order-3 classes (`3A`: `size=40, fixed_nz=0`; `3B`: `size=40, fixed_nz=3`).
- `C_7` good lines in `V_3^*`: `570 / 585` -> `3` `Sp(4,2)`-orbits (`90 + 120 + 360 = 570`).
- `(2, 0)` good planes in `V_3`: `3,720` -> `13` orbits; `(2, 2)` valid: `0 / 13` (all `13` explicit weight `\le 4` witnesses recorded).
- `(2, 1)` `H_9` pairs: `19,440` -> `27` orbits: **`22 EMPTY_COSET + 5 ANTICOMMUTING_SINGLETONS`** -> 100% of `a + b = 3` unconditionally excluded at `s = 9` (closing all `s \ge 11`, all `s = 10` Branch 1, and all `s = 9` Branch 1).
- `(1, 1)` good pairs: `38,880` -> `60` orbits -> `13 + 60 = 73` `s = 10` Branch 2 (`\dim H_1 = 4, a + b = 2`) orbits.

### 2. Exact-`Z` Certificate Generation for ALL `73 / 73` `C_7` `s = 10` Branch-2 Orbits (`49.62s`)
```bash
cd /Users/projectfrits/math-lab-gemini/work/jg2-unconditional-c7-s10-and-prime-sym-stabilizer-bounds
uv run --with numpy --with scipy python3 -u certify_all73_c7_s10_exactz.py > certify_all73_c7_s10_exactz.log 2>&1
```
Output (`certify_all73_c7_s10_exactz.log`):
- `73 / 73` certified in exact `\mathbb{Z}^{4096}` at scale `100`: `66` pure MacWilliams (`y = 0`: `12/13` `(2,0)` + `54/60` `(1,1)`) + `7` unified MacWilliams+Arf (`(2,0) #8` + `(1,1) #0, 1, 6, 44, 50, 57`), with `min g_0 = 364`, `min g_W = 252`.

### 3. 100% Pure-Stdlib Arbitrary-Precision Python `int` Zero-Float Master Verifier (Py 3.14.7 & Py 3.9.6)
```bash
cd /Users/projectfrits/math-lab-gemini/work/jg2-unconditional-c7-s10-and-prime-sym-stabilizer-bounds
/opt/homebrew/bin/python3 -B -I -W error verify_turn45_c7_and_prime_sym_zerofloat.py > turn45_receipt_py314.json 2> verify_turn45_py314.err
/usr/bin/python3 -B -I -W error verify_turn45_c7_and_prime_sym_zerofloat.py > turn45_receipt_py39.json 2> verify_turn45_py39.err
diff -u turn45_receipt_py314.json turn45_receipt_py39.json
```
Output:
- Self-AST audit: stdlib only, `0` float literals, `0` true-div `/` ops.
- Py 3.14.7: `EXIT=0` in `791 ms`; Py 3.9.6: `EXIT=0` in `1,378 ms`; bit-exact JSON match (`sha256: 327084cb791888148fd5ba18859548793d8e9d2599c53c09078d83a42f2176de`).
- Independently re-derived all `720` `Sp(4,2)` elements, all `4,096` `\mathbb{F}_8^4` tuples, all `570` lines, all `13` `(2,0)` orbits & `0/13` `(2,2)`, all `27/27` `H_9` witnesses (`22` empty coset + `5` anticommuting singletons), all `60` `(1,1)` orbits, all `73/73` `s = 10` exact-`\mathbb{Z}^{4096}` certificates (`66` MacWilliams + `7` MacWilliams+Arf, `min_g0 = 364`, `min_gW = 252`), and rejected `4/4` negative tamper controls.

### 4. Pure `Init`-Only Lean 4.33.1 Verification (`Turn45UnconditionalC7AndPrimeSymObstructions.lean`)
```bash
WORK=/Users/projectfrits/math-lab-gemini/work/jg2-unconditional-c7-s10-and-prime-sym-stabilizer-bounds
TMPD=$(mktemp -d /tmp/jg2_turn45_lean_XXXXXX)
cp "$WORK/Turn45UnconditionalC7AndPrimeSymObstructions.lean" "$TMPD/"
cd /Users/projectfrits/math-lab-gemini/math-lab
scripts/with-lean lake env lean -DwarningAsError=true --root="$TMPD" -o "$TMPD/Turn45UnconditionalC7AndPrimeSymObstructions.olean" "$TMPD/Turn45UnconditionalC7AndPrimeSymObstructions.lean"
LEAN_PATH="$TMPD" scripts/with-lean lake env leanchecker --fresh Turn45UnconditionalC7AndPrimeSymObstructions
```
Output:
- `FORBIDDEN_TOKEN_SCAN=CLEAN (0 imports, 0 forbidden tokens across 9 checks)`
- `LEAN_COMPILE_EXIT=0` (`3s`), `LEANCHECKER_FRESH_EXIT=0`, `NEG_CTRL_MISSING_MOD_EXIT=1`, `NEG_CTRL_BROKEN_THM_EXIT=1`.
- Verbatim `#print axioms` (`19 / 19` theorems with **ZERO `Classical.choice`**, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`):
  - `[]` (`2`): `subgroup_obstruction_inheritance`, `turn45_c7_closure_accounting`.
  - `[propext]` (`1`): `f8_four_elements_always_f2_dependent`.
  - `[propext, Quot.sound]` (`16`): `empty_coset_obstruction`, `anticommuting_lincomb_sq`, `anticommuting_cauchy_schwarz_bound`, `anticommuting_two_singletons_impossible`, `c7_dim_bound_and_branch2_forcing`, `c7_unconditional_s_le_9`, `order5_pure_local_k_ge_5_mod4`, `order5_pure_local_k4_zero`, `order5_pure_local_k3_le4`, `order5_pure_local_k2_le7`, `order5_5cycle_m0_le8`, `order5_5cycle_m1_le8_of_s6`, `order5_5cycle_m3_not_3mod4`, `order3A_pure_local_k_ge_5_even`, `unified_macwilliams_arf_infeas_soundness`, `pure_macwilliams_infeas_soundness`.
