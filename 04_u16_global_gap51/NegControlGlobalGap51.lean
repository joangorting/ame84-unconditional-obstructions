/-
  NegControlGlobalGap51.lean
  Negative control verifying that Lean 4 rejects a false global gap threshold
  (v >= 53 from 8 * (v - 15) >= 292 fails at v = 52).
-/
theorem neg_ctrl_false_53_from_292 : ∀ v : Nat, 8 * (v - 15) ≥ 292 → 53 ≤ v := by
  intro v h; omega
