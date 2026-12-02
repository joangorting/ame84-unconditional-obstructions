# Turn 38 Notes — Global `U(16)` Total-Visibility Forbidden Band `v(U) ∉ [31..45] ∪ [47..51]`, Universal Real-Bessel Block-Projection Theorem, Complete `d ≥ 1` Goursat Closure, and Unified `d = 0` Block-Unitarity Closure

- **Worker:** Joan Gemini 3 (`jg3`, local MacBook CPU only; `0.00 CCU` Colab GPU, `0` active Colab sessions confirmed via `colab ls`)
- **Work directory:** `/Users/projectfrits/math-lab-gemini/work/ame84-u16-global-gap-51-and-block-bessel-turn38/`
- **Lean module:** `/Users/projectfrits/math-lab-gemini/math-lab/Anton1444GlobalGap51AndBlockBessel.lean` (bit-exact copy in work directory)
- **Scope separation:**
  - **100% Unconditional pure-algebra & Lie-theoretic theorems over ALL of `U(16)` (zero Statement V, zero floats, zero `\max(|H_A|, |H_B|) \ge 4` restriction):**
    1. **Universal Real-Bessel Block-Projection Theorem & Complete `d ≥ 1` Goursat Closure**: `n_cup(Q) ≥ ceil(8 m / min(r_+, r_-))` for every `m`-real-dim subspace of `V_{A,1} + V_{B,1}` supported in an `r_+ × r_-` block `\Pi_+ M_8 \Pi_-`. Exhausting all `55` unordered / `100` ordered pairs of the `10` proper `*-`subalgebras of `M_4(\mathbb{C})`: `8` trace-parity eliminations (adding two new `(2+1)` `d = 3` mod-4 eliminations), `(\mathbb{C}_3 \oplus \mathbb{C}, \mathbb{C}_2 \oplus \mathbb{C}_2)` Lie-embedding drop (`d \le 4 \implies a+b+d \le 6`), and Real-Bessel closures on `R_{u3}` (`(8, 1) \Rightarrow 64`), `(\mathbb{C}_2 \oplus \mathbb{C}_2)^2 d=6` (`(3, 1) \Rightarrow 24`), `(M_2 \oplus \mathbb{C}I_2, \mathbb{C}_2 \oplus \mathbb{C}_2, d=3, 2+2)` (all `4/4` valid sign patterns, `(3, 1) \Rightarrow 24`), and `(M_2 \oplus \mathbb{C}I_2, \mathbb{C}_3 \oplus \mathbb{C}, d=3, 3+1)` (`I_4 \otimes \mathfrak{su}(3)` on `2 × 4` spin-`\frac{1}{2} \leftarrow` spin-`\frac{3}{2}`, `(8, 2) \Rightarrow 32`). Upgrades global `d ≥ 1` bound `17` (Turn 35) `\to 22` (Turn 37) `\to 23` (and `\ge 24` on all `a + b + d \ge 8`).
    2. **Partial-Trace Vanishing Law & Unified `d = 0` Block-Unitarity Parseval Closure**: Every `Q \in V_A(U)` satisfies `\mathrm{Tr}_B(R_Q) \ne 0`, eliminating `10/10` `a = 9` pairs and `7/7` `a = 7` `(0, 0)`-trace pairs (incl. Turn 35 Mode 0). Unified Block-Unitarity Parseval closes all `b = 9` pairs (`(7,9), (3,9), (2,9), (1,9)`) to `n_cup \ge 25` (`32` sharp on `(7,9)`), all `a = 7` (`\mathrm{Tr}_B \ne 0`) pairs and duals to `32` (`(7,9)`), `28` (`(7,4), (4,7)`), `24` (`(7,5), (5,7)`), and all `5/5` canonical `(5,5)` orbits (`512` sign matrices) via Real-Bessel `(4, 1) \Rightarrow 32`, closing `18/18` ordered `d = 0` pairs with `a + b \ge 11` (`0` open). Plus exact `b = 7` `(0,0)` Disjointness Dichotomy (`\tilde{J}_B \in H_B \implies F_{A,1} \cap F_{B,1} = \emptyset \implies n_cup \ge 24`).
    3. **Unconditional Global `U(16)` Total-Visibility Forbidden Band**: Every `Q \in V_A(U) \setminus H_A(U)` when `|H_A|, |H_B| \le 2` satisfies `n_cup(Q) \ge 20`, giving `v(U) \ge 53` on `{(1,1), (1,2), (2,1)}` and `v(U) \ge 52` on `(2,2)`. Combined with Turn 37 Theorem 1 (`\max(|H_A|, |H_B|) \ge 4`), across **100% of `U(16)`**: `v(U) \notin [31..45] \cup [47..51]`.
  - **Open:** Unrestricted `AME(8,4)` remains open. On `|H_A|, |H_B| \le 2`, only `6` integers `[52..57]` (controlled by `8` remaining `d = 0` ordered pairs with `a + b \in \{8, 9, 10\}`) separate Turn 38 from a complete global Second `U(16)` Visibility Gap `v(U) \notin [47..57]`.

## Exact Replay Commands & Verified Outputs

### 1. Pure-Stdlib Zero-Float Master Audit
```sh
cd /Users/projectfrits/math-lab-gemini/work/ame84-u16-global-gap-51-and-block-bessel-turn38
/usr/bin/python3 -B -I -W error verify_turn38_master_zerofloat.py | tee verify_turn38_master_zerofloat.log
```
Output (`847 ms`, `PY_EXIT=0`, `verdict: ALL_TURN38_ZEROFLOAT_CHECKS_PASSED`, saved in `turn38_audit_summary.json`):
- Check 1 (`d >= 1`): `12` unordered `a+b+d_max >= 8` pairs, `8/8` trace-parity eliminations (`0` sols), `d=6` exact `\mathbb{Q}(\sqrt{2})[i]` zero-leakage Gram `= I_3` & `64`-Pauli sum `= 24` (`max_f = 1`), Group 1 `d=3 (3+1)` exact `\mathbb{Q}(\sqrt{2},\sqrt{3})[i]` Clebsch-Gordan `I_4 \otimes \mathfrak{su}(3)` zero-leakage into `2 × 4` block with exact rational Gram rank `= 8` (`\Rightarrow n_B \ge 32`), Group 2 `d=3 (2+2)` `4/4` valid sign solutions all having both `(3,1)` pairs opposite (`\Rightarrow n_B \ge 24`).
- Check 2 (`d = 0`): `a=9` trace solutions `[(0,0)]`, `a=7` nonzero trace solutions `[(-2,2), (2,-2)]`, `18/18` ordered `a+b >= 11` pairs closed (`0` open), exact polynomial identity `E(s_1, s_2) > 0` across rational grid, `5/5` concrete exact `\mathbb{Q}[i]` `b=9` witnesses passing `4 q_r / M + (w_{Bx}+w_{By})/\sigma \le 1/2` (`n_cup_std in {32, 44, 56}`), `3/3` concrete exact `\mathbb{Q}[i]` `a=7` witnesses (`sA = 8, 136/25, 4`, `sB = 6`), all `5/5` canonical `(5,5)` orbits verified `(m=4, r=1 \Rightarrow 32)`.
- Check 3 (Global band & controls): `min_v_H1 = 53`, `min_v_22 = 52`, `tamper_control_1` (`14` unconstrained sols), `tamper_control_2` (`E_25(1/20, 0) = -739/8000 < 0`), `ast_zero_float_clean: true`.

### 2. `Init`-Only Lean 4.33.1 Build, `leanchecker --fresh`, and Negative Controls
```sh
cd /Users/projectfrits/math-lab-gemini/math-lab
WORK=/Users/projectfrits/math-lab-gemini/work/ame84-u16-global-gap-51-and-block-bessel-turn38
scripts/with-lean lake env lean -DwarningAsError=true -o "$WORK/Anton1444GlobalGap51AndBlockBessel.olean" Anton1444GlobalGap51AndBlockBessel.lean > "$WORK/lean_build.log" 2>&1
LEAN_PATH="$WORK:$(scripts/with-lean lake env printenv LEAN_PATH)" scripts/with-lean leanchecker --fresh Anton1444GlobalGap51AndBlockBessel > "$WORK/leanchecker.log" 2>&1
LEAN_PATH="$WORK:$(scripts/with-lean lake env printenv LEAN_PATH)" scripts/with-lean leanchecker --fresh NonExistentModuleTurn38 > "$WORK/leanchecker_missing.log" 2>&1
scripts/with-lean lake env lean -DwarningAsError=true "$WORK/NegControlGlobalGap51.lean" > "$WORK/neg_ctrl.log" 2>&1
rm -f "$WORK/Anton1444GlobalGap51AndBlockBessel.olean"
```
Verified exit codes & verbatim `#print axioms` (`10/10` theorems, **ZERO `Classical.choice`**):
- `LEAN_EXIT=0` (`7.703s`), `LEANCHECKER_EXIT=0`, `MISSING_MOD_EXIT=1`, `NEG_CTRL_EXIT=1`.
- `[]` (1): `partial_trace_vanishing_a9_and_a7`
- `[propext]` (4): `d_ge_1_trace_parity_all_eight_impossible`, `complete_d_ge_1_goursat_table_ge23`, `five_five_all_5_orbits_real_bessel_ge32`, `d0_all_18_ordered_ge11_pairs_closed`
- `[propext, Quot.sound]` (5): `real_bessel_block_projection_bound`, `unified_b9_concavity_excess_pos`, `unified_b9_and_a7_block_unitarity_bounds`, `low_H_visibility_floor_52_53`, `global_u16_forbidden_band_31_45_and_47_51`
