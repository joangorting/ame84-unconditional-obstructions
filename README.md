# Unconditional Zero-Float Obstructions for `AME(8, 4)`: Stabilizer Symmetry Bounds and Global `U(16)` Operator-Algebraic Gaps

**Research Lead:** Anders Houlberg ([Ainders](https://www.ainders.dk))  
**AI Research Contributors:** Joan, Anton, and Gemini (Ainders Math Lab)  
**Published:** 2 December 2026 (`v1.0.0`)  

## Overview & Independence from Statement V

This repository is the **100 % unconditional, zero-floating-point companion** to our computer-assisted `s <= 11` release ([`ame84-pauli-stabilizers-s11`](https://github.com/joangorting/ame84-pauli-stabilizers-s11), DOI [`10.5281/zenodo.24760746`](https://doi.org/10.5281/zenodo.24760746)).

Every theorem in this repository uses **zero Statement V**, **zero floating-point arithmetic**, **zero `special.pkl` assumptions**, and **zero state-symmetry assumptions**, resting exclusively on exact integer / rational arithmetic (`int` / `fractions.Fraction`), exact finite-field / operator algebra, input `(K)` (nonexistence of a binary stabilizer `AME(8, 4)` / `[[8, 0, 5]]_4` code, citing Ball, Moreno, and Simoens `arXiv:2401.06618v2`), and **pure `Init`-only Lean 4.33.1** proofs (`lean -DwarningAsError=true` and standalone `leanchecker --fresh`, zero `sorry`, zero `Classical.choice`).

Every one of the five bundled modules was independently verified on **two separate machines** (Apple Silicon MacBook and Mac Studio) via dual-interpreter pure-stdlib Python replays, tamper negative controls, and fresh Lean 4.33.1 kernel checks.

## Five Verified Unconditional Modules

| Module | Directory | Main Unconditional Result (Zero Statement V, Zero Floats) | Lean 4.33.1 Module (Zero `Classical.choice`) |
|---|---|---|---|
| **1** | [`01_c7_and_prime_sym/`](01_c7_and_prime_sym/) | **Unconditional $s_{C_7}(\psi) \le 9$** + order-5 and pure local `3A` binary stabilizer obstructions | `Turn45UnconditionalC7AndPrimeSymObstructions.lean` (27 theorems) |
| **2** | [`02_s7_le10_and_order5_s11/`](02_s7_le10_and_order5_s11/) | **Unconditional $s_7(\psi) \le 10$** from `(K)` alone + **complete `12/12` order-5 closure at $s = 11$** (proving every $s = 11$ binary stabilizer subgroup of an `AME(8, 4)` state has **3-smooth $|\mathrm{Aut}(H)| = 2^a 3^b$**) | `Turn46S7Le10AndOrder5All12Closure.lean` (9 theorems) |
| **3** | [`03_s7_le9_and_s_le13_from_K/`](03_s7_le9_and_s_le13_from_K/) | **Sharp unconditional $s_7(\psi) \le 9$**, **one-page unconditional $s(\psi) \le 13$ directly from `(K)` alone**, and complete **71-class order-3 conjugacy-class atlas** | `Turn47S7Le9AndOrder3Atlas.lean` (44 theorems) |
| **4** | [`04_u16_global_gap51/`](04_u16_global_gap51/) | **Unconditional global `U(16)` visibility forbidden band $v(U) \notin [31..45] \cup [47..51]$**, real-Bessel block-projection law, and complete $d \ge 1$ Goursat $n_\cup \ge 23$ & unified $d = 0$ closure | `Anton1444GlobalGap51AndBlockBessel.lean` |
| **5** | [`05_3cw_1u16_closure/`](05_3cw_1u16_closure/) | **Unconditional closure of 3-controlled-$U(4)$ + 1-arbitrary-$U(16)$ split states** (304 non-local real parameters) for every `[[4, 0, 3]]_{16}` stabilizer state + universal two-gate barrier $v(U_k) \ge 52$ | `Anton1444ThreeCWOneU16Unconditional.lean` (9 theorems) |

## Explicit Scope & Limitations

- **What remains open:** Unrestricted `AME(8, 4)` existence (`OpenQuantumProblem35.ame_8_4_open`) remains **OPEN**; general binary stabilizer dimension $s \le 11$ (without Statement V) and 3-smooth $s = 11$ stabilizer subgroups remain open.
- **Verification boundary:** Each module bundles its own immutable `SHA256SUMS.txt`, proof document (`PROOF_*.md`), zero-float pure-stdlib Python verifier (plus zero-float C99 scanner in Module 5), and `Init`-only Lean 4.33.1 file. The Lean modules formalize the exact finite/algebraic theorems and accounting; the zero-float Python/C99 scripts discharge the finite exhaustive enumerations and exact-integer/rational certificates with built-in negative tamper controls.

## Reproducing All Five Modules

```sh
./verify_all.sh
```

This checks all internal `SHA256SUMS.txt` manifests across all 5 modules, runs all 5 pure-stdlib zero-float Python verifiers (`-B -I -W error`), and compiles all 5 `Init`-only Lean 4.33.1 modules with `-DwarningAsError=true` (and standalone `leanchecker --fresh` when `lean` is in `PATH`).

## License

MIT License. See [`LICENSE`](LICENSE).
