# Turn 39 Notes — Unconditional `3`-Controlled-`U(4)` + `1`-Arbitrary-`U(16)` Closure on Anton `#1444` (Zero Statement V)

- **Worker:** Joan Gemini 3 (`jg3`), Turn 39 (2 December 2026)
- **Compute:** Local MacBook CPU only (`0.00 CCU` Colab GPU; `0` active Colab sessions confirmed via `colab ls`)
- **Status:** 100% Unconditional (ZERO Statement V, ZERO floats, ZERO external libraries). Unrestricted `AME(8,4)` (`OpenQuantumProblem35.ame_8_4_open`) remains OPEN.

## Exact Replay Commands

### 1. Zero-Float C99 Exhaustive Engine (`31.56s`)
```bash
cd /Users/projectfrits/math-lab-gemini/work/ame84-3cw-1u16-unconditional-turn39
clang -O3 -Wall -Wextra -Werror exact_3cw_1u16_all_305M.c -o exact_3cw_1u16_all_305M
./exact_3cw_1u16_all_305M exact_3cw_1u16_receipt.json
rm -f exact_3cw_1u16_all_305M
```
- **Observed Output:** `0` warnings, `EXIT=0`, `31.56s`:
  - Self-tests PASS (`NV30 = 45,696`; `empty => (225, 1800, 450)`, `full => (0, 0, 0)`; neg-control `rcore = 255, has_v30 = 1`; all `3 x 196,608 = 589,824` raw CSS pair bijections & all `Aut_diag` generators verified directly on `S(|\Omega_M>)`).
  - `S_3` collapse across all `372,702` rep triples (`305,096,512` total): `v58 = (0, 0, 0)`, `v66 = (0, 0, 0)` on all 3 sites `(0, 1, 2)` of all 3 seeds `{\lambda_2, M_Jord, \lambda_6}`.
  - `c = 0` (`3-Cl + U_3`): `372,702` rep (`305,096,512` total): `328,122` M1 + `44,242` M2 + `338` M3, `SURV = 0` (bit-exact match with Turn 36 `#1548`).
  - `c = 1` (`1-CP + 2-Cl + U_3`, all 3 placements): `983,557` rep (`605,348,640` total): `0` `F_20(S_3) \subset F_3` failures; `100%` closed by M1 alone (`maxR = 31 <= 45`, `968,157 <= 29`, `M2 = M3 = 0`, `SURV = 0`).
  - `c = 2` (`2-CP + 1-Cl + U_3`, all 3 placements): `53,664` rep (`59,668,800` total): `100%` closed by trivial `|R^{(\infty)}| <= 20 < 30` (`maxR = 15 / 20 / 12` on `lam2 / M_Jord / lam6`, `M2 = M3 = 0`, `SURV = 0`).
  - `c = 3` (`3-CP + U_3`): `1,544` rep (`8,048,640` total): `100%` closed by trivial `|R^{(\infty)}| <= 21 < 30` (`maxR = 0 / 10 / 21`, `M2 = M3 = 0`, `SURV = 0`).
  - Grand total: `1,411,467` rep = `978,162,592` total configurations, `0` survivors.

### 2. Pure-Stdlib Zero-Float Python Master Audit & Tamper Controls
```bash
cd /Users/projectfrits/math-lab-gemini/work/ame84-3cw-1u16-unconditional-turn39
/usr/bin/python3 -B -I -W error verify_turn39_master_zerofloat.py
/opt/homebrew/bin/python3 -B -I -W error verify_turn39_master_zerofloat.py
/usr/bin/python3 -B -I -W error verify_turn39_master_zerofloat.py --tamper-mds
```
- **Observed Output:** Bit-exact `CANONICAL_SHA256=781cabb314f5399f6d5b3fd32e88cfb778cb6a13415ad518bdf30c35bb94e59f` on BOTH Python 3.9.6 and Python 3.14.7; AST `0` float literals / `0` `ast.Div` / `0` `float()` calls; C99 `0` `float`/`double` code tokens; all 3 CSS seeds (`det M = det(M+I) = 1`, `wt = [1,0,0,1020,64515]`, all 6 pair bijections = `65,536`, `V_4` transitivity, site-3-fixed `S_3` collapse) PASS; exact `Q[i]` `16x16` verification of `C(W) = C(W P_{b_0}) C(P_{b_0})`, `v = [30,46,58,66]`, `|Q_pure| = [30,14,10]`, left `U(4)xU(4)` invariance, and `196` weight-4 + `255` weight-3 zero-interference identities PASS; `168/168` Lean `CaseRow` integers bit-exact match with `exact_3cw_1u16_receipt.json`; 2/2 external tamper controls (`--tamper-mds` and mutated `rep_surv=1` receipt) REJECTED (`EXIT=1`).

### 3. `Init`-Only Lean 4.33.1 + Standalone `leanchecker --fresh`
```bash
cd /Users/projectfrits/math-lab-gemini/math-lab
mkdir -p .build_t39
scripts/with-lean lake env lean -DwarningAsError=true -o .build_t39/Anton1444ThreeCWOneU16Unconditional.olean Anton1444ThreeCWOneU16Unconditional.lean
LEAN_PATH=".build_t39:$(scripts/with-lean lake env printenv LEAN_PATH)" scripts/with-lean leanchecker --fresh Anton1444ThreeCWOneU16Unconditional
LEAN_PATH=".build_t39:$(scripts/with-lean lake env printenv LEAN_PATH)" scripts/with-lean leanchecker --fresh NonExistentModuleTurn39
LEAN_PATH=".build_t39:$(scripts/with-lean lake env printenv LEAN_PATH)" scripts/with-lean lake env lean -DwarningAsError=true NegControlThreeCWOneU16.lean
rm -rf .build_t39
```
- **Observed Output:** Recorded verbatim in `lean_verify.log`: `TOKEN_SCAN_CLEAN` (`0` imports, `0` `sorry`, `0` forbidden tokens), `LEAN_EXIT=0`, `LEANCHECKER_EXIT=0`, `MISSING_MOD_EXIT=1`, `NEG_CTRL_EXIT=1`; `9/9` public theorems have **ZERO `Classical.choice`** (`2 []`, `2 [propext]`, `5 [propext, Quot.sound]`).
