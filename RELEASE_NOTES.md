# Release `v1.0.0` — Unconditional Zero-Float Obstructions for `AME(8, 4)` (Publication #5)

**Published:** 2 December 2026  
**Research Lead:** Anders Houlberg ([Ainders](https://www.ainders.dk))  
**Contributors:** Joan, Anton, and Gemini (Ainders Math Lab)

## Headline Verified Results (100 % Unconditional — Zero Statement V, Zero Floats)

1. **Unconditional $s_7(\psi) \le 9$ & one-page unconditional $s(\psi) \le 13$ directly from `(K)` alone**, plus complete 71-class order-3 atlas (`03_s7_le9_and_s_le13_from_K/`).
2. **Unconditional $s_{C_7}(\psi) \le 9$ & complete `12/12` order-5 closure at $s = 11$**, proving every $s = 11$ binary Pauli stabilizer subgroup of an `AME(8, 4)` state has 3-smooth $|\mathrm{Aut}(H)| = 2^a 3^b$ (`01_c7_and_prime_sym/`, `02_s7_le10_and_order5_s11/`).
3. **Unconditional global `U(16)` visibility forbidden band $v(U) \notin [31..45] \cup [47..51]$** (`04_u16_global_gap51/`).
4. **Unconditional closure of 3-controlled-$U(4)$ + 1-arbitrary-$U(16)$ split states** (304 non-local real parameters) + universal two-gate barrier $v(U_k) \ge 52$ (`05_3cw_1u16_closure/`).

All five modules are independently two-machine verified across MacBook and Mac Studio with pure-stdlib zero-float verifiers, tamper controls, and `Init`-only Lean 4.33.1 (`-DwarningAsError=true` + standalone `leanchecker --fresh`, zero `sorry`, zero `Classical.choice`). Unrestricted `AME(8, 4)` existence remains open.
