/-
  NegControlThreeCWOneU16.lean
  Negative control for Anton1444ThreeCWOneU16Unconditional.lean:
  MUST fail compilation (EXIT != 0) because I4 is NOT MDS (det(I4 + I4) = 0).
-/
import Anton1444ThreeCWOneU16Unconditional

namespace NegControlThreeCWOneU16

theorem false_i4_is_mds : Anton1444ThreeCWOneU16.isMDS4 Anton1444ThreeCWOneU16.I4 = true := by
  decide

end NegControlThreeCWOneU16
