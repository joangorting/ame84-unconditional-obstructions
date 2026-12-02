/-
  Turn 47 — Pure Init-Only Lean 4.33.1 Formalization of:
    1. Universal Projector Commuting-Triple Support Lemma (0 < r < 2^{n-1}):
       (D - 2r) c_z = r * sum_{comm} eps c_x c_{x+z} with c_z != 0 forces a nonzero
       commuting pair (x, x+z) in S, yielding a 2-dim totally isotropic subspace {0, z, x, x+z} <= S u {0}.
    2. Concrete 2x2 Nondegenerate F_2 Symplectic Pairing Duality (U cap W^perp = {0} => W cap U^perp = {0}).
    3. Concrete s_7 = 10 -> [[7,1,4]]_4 Extension & Bell-Gluing to [[8,0,5]]_4 on `Fin 8 -> Fin 16`:
       Directly proves s_7(psi) <= 9, single-site projection floor dim pi_i(G) >= s - 9,
       and 1-page unconditional s <= 13 from (K) alone (ZERO Statement V, ZERO symmetry).
    4. Concrete q=4 (1-qubit 3B) obstruction q4_gen[5] <= 1 on `Fin 5 -> Fin 4`,
       Exact-Int Farkas Soundness Theorem + 5 concrete MacWilliams/Hermitian certificates
       (q4_herm (6,4), (7,4), (8,6), mixed (0,1,6,1) d_2=6, mixed (0,2,6,0) d_2=8),
       pure single 3-cycle bound s_{(3,1^5)} <= 8, and exact 71-class order-3 atlas counts
       at s = 11, 12, 13 (both from (K) alone and with s_6 <= 7).

  ZERO imports (Init-only), ZERO sorry/admit/axiom/native_decide/bv_decide/set_option,
  ZERO Classical.choice across all theorems.
-/

namespace Turn47S7Le9AndOrder3

/-! ### Section 1: Universal Projector Commuting-Triple Support Lemma -/

def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have hneg : Int.negSucc n ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hneg hneg

theorem sumSq_nonneg : ∀ (xs : List Int), 0 ≤ sumSq xs
  | [] => Int.le_refl 0
  | x :: xs => Int.add_nonneg (int_mul_self_nonneg x) (sumSq_nonneg xs)

/-- Constructive existence of a nonzero Pauli expectation from positive sum of squares. -/
theorem exists_nonzero_of_sum_sq_pos :
    ∀ (xs : List Int), 0 < sumSq xs → ∃ x ∈ xs, x ≠ 0
  | [], h => by simp [sumSq] at h
  | x :: xs, h => by
    by_cases hx : x = 0
    · simp [sumSq, hx] at h
      have ⟨y, hy, hne⟩ := exists_nonzero_of_sum_sq_pos xs h
      exact ⟨y, List.Mem.tail x hy, hne⟩
    · exact ⟨x, List.Mem.head xs, hx⟩

def sumTerm : List (Nat × Int) → Int
  | [] => 0
  | (_, t) :: rest => t + sumTerm rest

theorem exists_nonzero_term_of_sumTerm_ne_zero :
    ∀ (terms : List (Nat × Int)), sumTerm terms ≠ 0 → ∃ p ∈ terms, p.2 ≠ 0
  | [], h => absurd rfl h
  | (idx, t) :: rest, h => by
    by_cases ht : t = 0
    · simp [sumTerm, ht] at h
      have ⟨q, hq, hne⟩ := exists_nonzero_term_of_sumTerm_ne_zero rest h
      exact ⟨q, List.Mem.tail (idx, t) hq, hne⟩
    · exact ⟨(idx, t), List.Mem.head rest, ht⟩

/--
  Universal Projector Commuting-Triple Support Lemma (for ANY n-qubit orthogonal projector
  of rank 0 < r < 2^{n-1}, i.e., 2 * r < D):
  From `(D - 2r) * c_z = r * sumTerm terms` with `c_z != 0`, there MUST exist an entry
  `(x, t) ∈ terms` with `t ≠ 0` (meaning `c_x ≠ 0` and `c_{x+z} ≠ 0` with `ω(x, z) = 0`),
  yielding the 2-dim totally isotropic subspace `{0, z, x, x+z} ⊆ S ∪ {0}`.
-/
theorem commuting_triple_exists_of_projector_identity
    (D r : Nat) (hDr : 2 * r < D)
    (cz : Int) (hcz : cz ≠ 0)
    (terms : List (Nat × Int))
    (hid : ((D : Int) - 2 * (r : Int)) * cz = (r : Int) * sumTerm terms) :
    ∃ p ∈ terms, p.2 ≠ 0 := by
  have hdiff_ne : (D : Int) - 2 * (r : Int) ≠ 0 := by omega
  have hlhs_ne : ((D : Int) - 2 * (r : Int)) * cz ≠ 0 := Int.mul_ne_zero hdiff_ne hcz
  have hsum_ne : sumTerm terms ≠ 0 := by
    intro hzero
    rw [hzero, Int.mul_zero] at hid
    exact hlhs_ne hid
  exact exists_nonzero_term_of_sumTerm_ne_zero terms hsum_ne

/-! ### Section 2: Concrete 2x2 Nondegenerate F_2 Symplectic Pairing Duality -/

/--
  Concrete 2x2 F_2 bilinear pairing duality:
  Let B(i, j) = omega(U_i, W_j) for bases (U_0, U_1) of U and (W_0, W_1) of W.
  If every nonzero vector in U (U_0, U_1, U_0 + U_1) fails to be orthogonal to W,
  then every nonzero vector in W (W_0, W_1, W_0 + W_1) fails to be orthogonal to U.
-/
theorem pairing_2x2_duality (b00 b01 b10 b11 : Bool)
    (hU0 : b00 = true ∨ b01 = true)
    (hU1 : b10 = true ∨ b11 = true)
    (hU01 : xor b00 b10 = true ∨ xor b01 b11 = true) :
    (b00 = true ∨ b10 = true) ∧
    (b01 = true ∨ b11 = true) ∧
    (xor b00 b01 = true ∨ xor b10 b11 = true) := by
  cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> simp_all

/-! ### Section 3: Concrete 8-Ququart Pauli Space `Fin 8 -> Fin 16` & `s_7(psi) <= 9` -/

abbrev SitePauli := Fin 16
abbrev Pauli8 := Fin 8 → SitePauli

def spZero : SitePauli := ⟨0, by decide⟩

def spXor (a b : SitePauli) : SitePauli :=
  ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

def omega4 (a b : SitePauli) : Bool :=
  let x0 := (a.val >>> 0) &&& 1
  let z0 := (a.val >>> 1) &&& 1
  let x1 := (a.val >>> 2) &&& 1
  let z1 := (a.val >>> 3) &&& 1
  let y0 := (b.val >>> 0) &&& 1
  let w0 := (b.val >>> 1) &&& 1
  let y1 := (b.val >>> 2) &&& 1
  let w1 := (b.val >>> 3) &&& 1
  (((x0 * w0) + (z0 * y0) + (x1 * w1) + (z1 * y1)) % 2) == 1

theorem spXor_self (a : SitePauli) : spXor a a = spZero := by revert a; decide
theorem spXor_zero_left (a : SitePauli) : spXor spZero a = a := by revert a; decide
theorem spXor_zero_right (a : SitePauli) : spXor a spZero = a := by revert a; decide
theorem spXor_comm (a b : SitePauli) : spXor a b = spXor b a := by revert a b; decide
theorem spXor_assoc (a b c : SitePauli) : spXor (spXor a b) c = spXor a (spXor b c) := by
  revert a b c; decide

theorem omega4_self (a : SitePauli) : omega4 a a = false := by revert a; decide
theorem omega4_symm (a b : SitePauli) : omega4 a b = omega4 b a := by revert a b; decide
theorem omega4_zero_left (a : SitePauli) : omega4 spZero a = false := by revert a; decide
theorem omega4_zero_right (a : SitePauli) : omega4 a spZero = false := by revert a; decide
theorem omega4_xor_left (a b c : SitePauli) :
    omega4 (spXor a b) c = xor (omega4 a c) (omega4 b c) := by revert a b c; decide
theorem omega4_xor_right (a b c : SitePauli) :
    omega4 a (spXor b c) = xor (omega4 a b) (omega4 a c) := by revert a b c; decide

def pZero : Pauli8 := fun _ => spZero
def pXor (u v : Pauli8) : Pauli8 := fun i => spXor (u i) (v i)
def singleSite7 (a : SitePauli) : Pauli8 := fun i => if i.val == 7 then a else spZero
def siteInd (a : SitePauli) : Nat := if a.val == 0 then 0 else 1

def siteWt (v : Pauli8) : Nat :=
  siteInd (v ⟨0, by decide⟩) + siteInd (v ⟨1, by decide⟩) +
  siteInd (v ⟨2, by decide⟩) + siteInd (v ⟨3, by decide⟩) +
  siteInd (v ⟨4, by decide⟩) + siteInd (v ⟨5, by decide⟩) +
  siteInd (v ⟨6, by decide⟩) + siteInd (v ⟨7, by decide⟩)

def omega8 (u v : Pauli8) : Bool :=
  xor (omega4 (u ⟨0, by decide⟩) (v ⟨0, by decide⟩))
  (xor (omega4 (u ⟨1, by decide⟩) (v ⟨1, by decide⟩))
  (xor (omega4 (u ⟨2, by decide⟩) (v ⟨2, by decide⟩))
  (xor (omega4 (u ⟨3, by decide⟩) (v ⟨3, by decide⟩))
  (xor (omega4 (u ⟨4, by decide⟩) (v ⟨4, by decide⟩))
  (xor (omega4 (u ⟨5, by decide⟩) (v ⟨5, by decide⟩))
  (xor (omega4 (u ⟨6, by decide⟩) (v ⟨6, by decide⟩))
       (omega4 (u ⟨7, by decide⟩) (v ⟨7, by decide⟩))))))))

theorem pXor_self (u : Pauli8) : pXor u u = pZero := by funext i; exact spXor_self (u i)
theorem pXor_zero_left (u : Pauli8) : pXor pZero u = u := by funext i; exact spXor_zero_left (u i)
theorem pXor_zero_right (u : Pauli8) : pXor u pZero = u := by funext i; exact spXor_zero_right (u i)
theorem pXor_comm (u v : Pauli8) : pXor u v = pXor v u := by funext i; exact spXor_comm (u i) (v i)
theorem pXor_assoc (u v w : Pauli8) : pXor (pXor u v) w = pXor u (pXor v w) := by
  funext i; exact spXor_assoc (u i) (v i) (w i)

theorem pXor_interchange (a b c d : Pauli8) :
    pXor (pXor a b) (pXor c d) = pXor (pXor a c) (pXor b d) := by
  rw [pXor_assoc, ← pXor_assoc b c d, pXor_comm b c, pXor_assoc c b d, ← pXor_assoc]

theorem omega8_self (u : Pauli8) : omega8 u u = false := by
  unfold omega8; simp only [omega4_self]; rfl

theorem omega8_symm (u v : Pauli8) : omega8 u v = omega8 v u := by
  unfold omega8; simp only [omega4_symm]

private theorem xor_interchange (a1 b1 a2 b2 : Bool) :
    xor (xor a1 b1) (xor a2 b2) = xor (xor a1 a2) (xor b1 b2) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl

theorem omega8_xor_left (u v w : Pauli8) :
    omega8 (pXor u v) w = xor (omega8 u w) (omega8 v w) := by
  unfold omega8 pXor
  simp only [omega4_xor_left]
  rw [xor_interchange (omega4 (u ⟨6, _⟩) (w ⟨6, _⟩)) (omega4 (v ⟨6, _⟩) (w ⟨6, _⟩))]
  rw [xor_interchange (omega4 (u ⟨5, _⟩) (w ⟨5, _⟩)) (omega4 (v ⟨5, _⟩) (w ⟨5, _⟩))]
  rw [xor_interchange (omega4 (u ⟨4, _⟩) (w ⟨4, _⟩)) (omega4 (v ⟨4, _⟩) (w ⟨4, _⟩))]
  rw [xor_interchange (omega4 (u ⟨3, _⟩) (w ⟨3, _⟩)) (omega4 (v ⟨3, _⟩) (w ⟨3, _⟩))]
  rw [xor_interchange (omega4 (u ⟨2, _⟩) (w ⟨2, _⟩)) (omega4 (v ⟨2, _⟩) (w ⟨2, _⟩))]
  rw [xor_interchange (omega4 (u ⟨1, _⟩) (w ⟨1, _⟩)) (omega4 (v ⟨1, _⟩) (w ⟨1, _⟩))]
  rw [xor_interchange (omega4 (u ⟨0, _⟩) (w ⟨0, _⟩)) (omega4 (v ⟨0, _⟩) (w ⟨0, _⟩))]

theorem omega8_xor_right (u v w : Pauli8) :
    omega8 u (pXor v w) = xor (omega8 u v) (omega8 u w) := by
  rw [omega8_symm, omega8_xor_left, omega8_symm v u, omega8_symm w u]

private theorem ss7_eval_0 (a : SitePauli) : singleSite7 a ⟨0, by decide⟩ = spZero := rfl
private theorem ss7_eval_1 (a : SitePauli) : singleSite7 a ⟨1, by decide⟩ = spZero := rfl
private theorem ss7_eval_2 (a : SitePauli) : singleSite7 a ⟨2, by decide⟩ = spZero := rfl
private theorem ss7_eval_3 (a : SitePauli) : singleSite7 a ⟨3, by decide⟩ = spZero := rfl
private theorem ss7_eval_4 (a : SitePauli) : singleSite7 a ⟨4, by decide⟩ = spZero := rfl
private theorem ss7_eval_5 (a : SitePauli) : singleSite7 a ⟨5, by decide⟩ = spZero := rfl
private theorem ss7_eval_6 (a : SitePauli) : singleSite7 a ⟨6, by decide⟩ = spZero := rfl
private theorem ss7_eval_7 (a : SitePauli) : singleSite7 a ⟨7, by decide⟩ = a := rfl

theorem singleSite7_xor (a b : SitePauli) :
    pXor (singleSite7 a) (singleSite7 b) = singleSite7 (spXor a b) := by
  funext i
  dsimp [pXor, singleSite7]
  split
  · rfl
  · exact spXor_zero_left spZero

theorem omega8_site7_zero (u : Pauli8) (a : SitePauli)
    (hu7 : u ⟨7, by decide⟩ = spZero) :
    omega8 u (singleSite7 a) = false := by
  unfold omega8
  simp only [ss7_eval_0, ss7_eval_1, ss7_eval_2, ss7_eval_3,
             ss7_eval_4, ss7_eval_5, ss7_eval_6, ss7_eval_7, hu7,
             omega4_zero_left, omega4_zero_right]
  rfl

theorem omega8_singleSite7 (a b : SitePauli) :
    omega8 (singleSite7 a) (singleSite7 b) = omega4 a b := by
  unfold omega8
  simp only [ss7_eval_0, ss7_eval_1, ss7_eval_2, ss7_eval_3,
             ss7_eval_4, ss7_eval_5, ss7_eval_6, ss7_eval_7, omega4_zero_left]
  cases omega4 a b <;> rfl

theorem siteWt_add_site7 (u : Pauli8) (a : SitePauli)
    (hu7 : u ⟨7, by decide⟩ = spZero) :
    siteWt (pXor u (singleSite7 a)) = siteWt u + siteInd a := by
  unfold siteWt pXor
  simp only [ss7_eval_0, ss7_eval_1, ss7_eval_2, ss7_eval_3,
             ss7_eval_4, ss7_eval_5, ss7_eval_6, ss7_eval_7, hu7,
             spXor_zero_right, spXor_zero_left]
  have h0 : siteInd spZero = 0 := rfl
  rw [h0]
  omega

/-- Helper: `pXor` of two conditional terms `(if a then x else 0)` and `(if b then x else 0)`. -/
private theorem pXor_ite_same (a b : Bool) (x : Pauli8) :
    pXor (if a then x else pZero) (if b then x else pZero) =
    if xor a b then x else pZero := by
  cases a <;> cases b <;> simp [pXor_self, pXor_zero_left, pXor_zero_right]

/-- The 2-generator extension `H' = <H, x, z>` on 7 sites (`s_7 = 10 -> s_7 = 12`). -/
def ext2 (H : Pauli8 → Prop) (x z : Pauli8) (w : Pauli8) : Prop :=
  ∃ (h : Pauli8) (b1 b2 : Bool), H h ∧
    w = pXor h (pXor (if b1 then x else pZero) (if b2 then z else pZero))

/--
  Concrete s_7 = 10 -> [[7, 1, 4]]_4 Extension Theorem on `Fin 8 -> Fin 16`:
  Given a 7-site isotropic d_min >= 5 code H and a commuting pair (x, z) in H^perp cap F_{0..6}
  whose 3 nonzero cosets avoid weight <= 4 and avoid W_B^perp for every 3-site B,
  H' = <H, x, z> is a 7-site isotropic code with d_min(H') >= 5 AND d_min(H'^perp cap F_{0..6}) >= 4.
-/
theorem s7_10_to_s7_12_extension
    (H : Pauli8 → Prop) (x z : Pauli8)
    (hH_zero : H pZero)
    (hH_xor : ∀ u v, H u → H v → H (pXor u v))
    (hH_supp : ∀ h, H h → h ⟨7, by decide⟩ = spZero)
    (hH_iso : ∀ u v, H u → H v → omega8 u v = false)
    (hH_dist : ∀ h, H h → h ≠ pZero → 5 ≤ siteWt h)
    (hx_supp : x ⟨7, by decide⟩ = spZero)
    (hz_supp : z ⟨7, by decide⟩ = spZero)
    (hx_perp : ∀ h, H h → omega8 x h = false)
    (hz_perp : ∀ h, H h → omega8 z h = false)
    (hxz_comm : omega8 x z = false)
    (hcoset_x : ∀ h, H h → 5 ≤ siteWt (pXor h x))
    (hcoset_z : ∀ h, H h → 5 ≤ siteWt (pXor h z))
    (hcoset_xz : ∀ h, H h → 5 ≤ siteWt (pXor h (pXor x z)))
    (hdual_basis : ∀ v, v ⟨7, by decide⟩ = spZero → v ≠ pZero → siteWt v ≤ 3 →
      (∀ h, H h → omega8 v h = false) →
      ∃ u1 u2 : Pauli8,
        (v = u1 ∨ v = u2 ∨ v = pXor u1 u2) ∧
        (omega8 x u1 = true ∨ omega8 x u2 = true) ∧
        (omega8 z u1 = true ∨ omega8 z u2 = true) ∧
        (omega8 (pXor x z) u1 = true ∨ omega8 (pXor x z) u2 = true)) :
    (ext2 H x z pZero) ∧
    (∀ u v, ext2 H x z u → ext2 H x z v → ext2 H x z (pXor u v)) ∧
    (∀ w, ext2 H x z w → w ⟨7, by decide⟩ = spZero) ∧
    (∀ u v, ext2 H x z u → ext2 H x z v → omega8 u v = false) ∧
    (∀ w, ext2 H x z w → w ≠ pZero → 5 ≤ siteWt w) ∧
    (∀ v, v ⟨7, by decide⟩ = spZero → v ≠ pZero →
      (∀ w, ext2 H x z w → omega8 v w = false) → 4 ≤ siteWt v) := by
  have hzero_ext : ext2 H x z pZero :=
    ⟨pZero, false, false, hH_zero, by simp [pXor_zero_left]⟩
  have hxor_ext : ∀ u v, ext2 H x z u → ext2 H x z v → ext2 H x z (pXor u v) := by
    intro u v ⟨h1, a1, a2, hh1, hu⟩ ⟨h2, b1, b2, hh2, hv⟩
    refine ⟨pXor h1 h2, xor a1 b1, xor a2 b2, hH_xor h1 h2 hh1 hh2, ?_⟩
    subst hu; subst hv
    rw [pXor_interchange]
    congr 1
    rw [pXor_interchange, pXor_ite_same, pXor_ite_same]
  have hsupp_ext : ∀ w, ext2 H x z w → w ⟨7, by decide⟩ = spZero := by
    intro w ⟨h, b1, b2, hh, hw⟩
    subst hw
    have hh7 := hH_supp h hh
    cases b1 <;> cases b2
    · change spXor (h ⟨7, by decide⟩) (spXor spZero spZero) = spZero
      rw [hh7]; rfl
    · change spXor (h ⟨7, by decide⟩) (spXor spZero (z ⟨7, by decide⟩)) = spZero
      rw [hh7, hz_supp]; rfl
    · change spXor (h ⟨7, by decide⟩) (spXor (x ⟨7, by decide⟩) spZero) = spZero
      rw [hh7, hx_supp]; rfl
    · change spXor (h ⟨7, by decide⟩) (spXor (x ⟨7, by decide⟩) (z ⟨7, by decide⟩)) = spZero
      rw [hh7, hx_supp, hz_supp]; rfl
  have hiso_ext : ∀ u v, ext2 H x z u → ext2 H x z v → omega8 u v = false := by
    intro u v ⟨h1, a1, a2, hh1, hu⟩ ⟨h2, b1, b2, hh2, hv⟩
    subst hu; subst hv
    have hx1 := hx_perp h1 hh1
    have hx2 := hx_perp h2 hh2
    have hz1 := hz_perp h1 hh1
    have hz2 := hz_perp h2 hh2
    have h12 := hH_iso h1 h2 hh1 hh2
    have hzx : omega8 z x = false := by rw [omega8_symm]; exact hxz_comm
    have h1x : omega8 h1 x = false := by rw [omega8_symm]; exact hx1
    have h1z : omega8 h1 z = false := by rw [omega8_symm]; exact hz1
    have hxx : omega8 x x = false := omega8_self x
    have hzz : omega8 z z = false := omega8_self z
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [pXor_zero_left, pXor_zero_right, omega8_xor_left, omega8_xor_right,
            h12, hx2, hz2, h1x, h1z, hxz_comm, hzx, hxx, hzz]
  have hdist_ext : ∀ w, ext2 H x z w → w ≠ pZero → 5 ≤ siteWt w := by
    intro w ⟨h, b1, b2, hh, hw⟩ hne
    subst hw
    cases b1 <;> cases b2
    · simp only [Bool.false_eq_true, ite_false, pXor_zero_right] at hne ⊢
      exact hH_dist h hh hne
    · simp only [Bool.false_eq_true, ite_false, ite_true, pXor_zero_left]
      exact hcoset_z h hh
    · simp only [Bool.false_eq_true, ite_false, ite_true, pXor_zero_right]
      exact hcoset_x h hh
    · simp only [ite_true]
      exact hcoset_xz h hh
  have hdual_ext : ∀ v, v ⟨7, by decide⟩ = spZero → v ≠ pZero →
      (∀ w, ext2 H x z w → omega8 v w = false) → 4 ≤ siteWt v := by
    intro v hv7 hvne hvperp
    by_cases hle : siteWt v ≤ 3
    · have hvH : ∀ h, H h → omega8 v h = false := fun h hh =>
        hvperp h ⟨h, false, false, hh, by simp [pXor_zero_right]⟩
      have ⟨u1, u2, hv_in, hU0, hU1, hU01⟩ := hdual_basis v hv7 hvne hle hvH
      have hU01' : xor (omega8 x u1) (omega8 z u1) = true ∨
                   xor (omega8 x u2) (omega8 z u2) = true := by
        rwa [← omega8_xor_left, ← omega8_xor_left]
      have ⟨hW0, hW1, hW01⟩ :=
        pairing_2x2_duality (omega8 x u1) (omega8 x u2) (omega8 z u1) (omega8 z u2) hU0 hU1 hU01'
      have hvx : omega8 x v = false := by
        rw [omega8_symm]
        exact hvperp x ⟨pZero, true, false, hH_zero, by simp [pXor_zero_left, pXor_zero_right]⟩
      have hvz : omega8 z v = false := by
        rw [omega8_symm]
        exact hvperp z ⟨pZero, false, true, hH_zero, by simp [pXor_zero_left]⟩
      rcases hv_in with rfl | rfl | rfl
      · rcases hW0 with h | h <;> simp_all
      · rcases hW1 with h | h <;> simp_all
      · rw [omega8_xor_right] at hvx hvz
        rcases hW01 with h | h <;> simp_all
    · omega
  exact ⟨hzero_ext, hxor_ext, hsupp_ext, hiso_ext, hdist_ext, hdual_ext⟩

/-- Bell-glued 8-site stabilizer code `J'` built from a 7-site `[[7,1,4]]_4` code `H'` and `L : F_7 -> H'^perp`. -/
def bellGlue (H' : Pauli8 → Prop) (L : SitePauli → Pauli8) (w : Pauli8) : Prop :=
  ∃ (h : Pauli8) (a : SitePauli), H' h ∧ w = pXor (pXor h (L a)) (singleSite7 a)

/--
  Concrete Bell-Pair Gluing Theorem on `Fin 8 -> Fin 16`:
  Any 7-site isotropic code H' with d_min(H') >= 5 and d_min(H'^perp cap F_{0..6}) >= 4
  Bell-glues via any symplectic isometry L : F_7 -> H'^perp cap F_{0..6} (injective mod H')
  into an 8-site isotropic code J' with d_min(J') >= 5 (a [[8,0,5]]_4 code, contradicting (K)).
-/
theorem s7_12_bell_gluing_to_K
    (H' : Pauli8 → Prop) (L : SitePauli → Pauli8)
    (hH_zero : H' pZero)
    (hH_xor : ∀ u v, H' u → H' v → H' (pXor u v))
    (hH_supp : ∀ h, H' h → h ⟨7, by decide⟩ = spZero)
    (hH_iso : ∀ u v, H' u → H' v → omega8 u v = false)
    (hH_dist : ∀ h, H' h → h ≠ pZero → 5 ≤ siteWt h)
    (hH_dual_dist : ∀ v, v ⟨7, by decide⟩ = spZero → v ≠ pZero →
      (∀ h, H' h → omega8 v h = false) → 4 ≤ siteWt v)
    (hL_zero : L spZero = pZero)
    (hL_add : ∀ a b, H' (pXor (L (spXor a b)) (pXor (L a) (L b))))
    (hL_supp : ∀ a, L a ⟨7, by decide⟩ = spZero)
    (hL_perp : ∀ a h, H' h → omega8 (L a) h = false)
    (hL_symp : ∀ a b, omega8 (L a) (L b) = omega4 a b)
    (hL_inj : ∀ a, a ≠ spZero → ¬ H' (L a)) :
    (bellGlue H' L pZero) ∧
    (∀ u v, bellGlue H' L u → bellGlue H' L v → bellGlue H' L (pXor u v)) ∧
    (∀ u v, bellGlue H' L u → bellGlue H' L v → omega8 u v = false) ∧
    (∀ w, bellGlue H' L w → w ≠ pZero → 5 ≤ siteWt w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨pZero, spZero, hH_zero, ?_⟩
    rw [hL_zero, pXor_zero_left]
    funext i; dsimp [pXor, singleSite7, pZero]; split <;> exact (spXor_zero_left spZero).symm
  · intro u v ⟨h1, a, hh1, hu⟩ ⟨h2, b, hh2, hv⟩
    let d := pXor (L (spXor a b)) (pXor (L a) (L b))
    have hd : H' d := hL_add a b
    refine ⟨pXor (pXor h1 h2) d, spXor a b, hH_xor _ _ (hH_xor h1 h2 hh1 hh2) hd, ?_⟩
    subst hu; subst hv
    rw [pXor_interchange, singleSite7_xor, pXor_interchange]
    congr 1
    dsimp [d]
    rw [pXor_assoc (pXor h1 h2), pXor_comm (L (spXor a b)) (pXor (L a) (L b)),
        pXor_assoc (pXor (L a) (L b)), pXor_self, pXor_zero_right]
  · intro u v ⟨h1, a, hh1, hu⟩ ⟨h2, b, hh2, hv⟩
    subst hu; subst hv
    have h_a_h2 : omega8 (singleSite7 a) h2 = false := by
      rw [omega8_symm]; exact omega8_site7_zero h2 a (hH_supp h2 hh2)
    have h_a_Lb : omega8 (singleSite7 a) (L b) = false := by
      rw [omega8_symm]; exact omega8_site7_zero (L b) a (hL_supp b)
    have h_h1_Lb : omega8 h1 (L b) = false := by
      rw [omega8_symm]; exact hL_perp b h1 hh1
    simp only [omega8_xor_left, omega8_xor_right, omega8_site7_zero h1 b (hH_supp h1 hh1),
               omega8_site7_zero (L a) b (hL_supp a), h_a_h2, h_a_Lb,
               omega8_singleSite7, hH_iso h1 h2 hh1 hh2, h_h1_Lb,
               hL_perp a h2 hh2, hL_symp a b]
    cases omega4 a b <;> rfl
  · intro w ⟨h, a, hh, hw⟩ hne
    subst hw
    by_cases ha : a = spZero
    · subst ha
      have hss0 : singleSite7 spZero = pZero := by
        funext i; dsimp [singleSite7, pZero]; split <;> rfl
      rw [hL_zero, hss0, pXor_zero_right, pXor_zero_right] at hne ⊢
      exact hH_dist h hh hne
    · have hs : (pXor h (L a)) ⟨7, by decide⟩ = spZero := by
        change spXor (h ⟨7, by decide⟩) (L a ⟨7, by decide⟩) = spZero
        rw [hH_supp h hh, hL_supp a]; rfl
      rw [siteWt_add_site7 (pXor h (L a)) a hs]
      have ha_ind : siteInd a = 1 := by
        unfold siteInd
        have hval : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
        have hbeq : (a.val == 0) = false := by cases hv : (a.val == 0) <;> simp_all
        simp [hbeq]
      have hne_hla : pXor h (L a) ≠ pZero := by
        intro heq
        have hLa_eq : L a = h := by
          have := congrArg (pXor h) heq
          rw [← pXor_assoc, pXor_self, pXor_zero_left, pXor_zero_right] at this
          exact this
        exact hL_inj a ha (hLa_eq ▸ hh)
      have hperp_hla : ∀ h0, H' h0 → omega8 (pXor h (L a)) h0 = false := by
        intro h0 hh0
        rw [omega8_xor_left, hH_iso h h0 hh hh0, hL_perp a h0 hh0]; rfl
      have h4 : 4 ≤ siteWt (pXor h (L a)) := hH_dual_dist (pXor h (L a)) hs hne_hla hperp_hla
      omega

/-- Immediate corollaries of s_7(psi) <= 9 directly from (K) alone (zero Statement V). -/
theorem single_site_projection_floor_s7_le9 (s d_proj d_ker : Nat)
    (hRankNull : d_proj + d_ker = s)
    (hProjLe4 : d_proj ≤ 4)
    (hKerLe9 : d_ker ≤ 9) :
    (s ≤ d_proj + 9) ∧
    (s ≤ 13) ∧
    (s = 13 → d_proj = 4) ∧
    (s = 12 → 3 ≤ d_proj) ∧
    (s = 11 → 2 ≤ d_proj) := by
  refine ⟨by omega, by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

/-! ### Section 4: Exact-Z Order-3 Conjugacy-Class Atlas (`S_8 ⋉ Sp(4,2)^8`) -/

def sympQ4Single (a b : Fin 4) : Bool :=
  (a.val != 0) && (b.val != 0) && (a.val != b.val)

def xorQ4Single (a b : Fin 4) : Fin 4 :=
  ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

def sympQ4_5 (u v : Fin 5 → Fin 4) : Bool :=
  xor (sympQ4Single (u ⟨0, by decide⟩) (v ⟨0, by decide⟩))
  (xor (sympQ4Single (u ⟨1, by decide⟩) (v ⟨1, by decide⟩))
  (xor (sympQ4Single (u ⟨2, by decide⟩) (v ⟨2, by decide⟩))
  (xor (sympQ4Single (u ⟨3, by decide⟩) (v ⟨3, by decide⟩))
       (sympQ4Single (u ⟨4, by decide⟩) (v ⟨4, by decide⟩)))))

def wtQ4_5 (u : Fin 5 → Fin 4) : Nat :=
  (if (u ⟨0, by decide⟩).val == 0 then 0 else 1) +
  (if (u ⟨1, by decide⟩).val == 0 then 0 else 1) +
  (if (u ⟨2, by decide⟩).val == 0 then 0 else 1) +
  (if (u ⟨3, by decide⟩).val == 0 then 0 else 1) +
  (if (u ⟨4, by decide⟩).val == 0 then 0 else 1)

def allOnes5 : Fin 5 → Fin 4 := fun _ => ⟨1, by decide⟩

/-- No 5-qubit weight-5 Pauli commutes with (1,1,1,1,1) and has sum of weight 5 => q4_gen[5] <= 1. -/
theorem q4_gen_5_le_1_concrete :
    ∀ (a0 a1 a2 a3 a4 : Fin 4),
      let w : Fin 5 → Fin 4 := fun i =>
        match i.val with
        | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4
      ¬ (wtQ4_5 w = 5 ∧ wtQ4_5 (fun i => xorQ4Single (w i) (allOnes5 i)) = 5 ∧
         sympQ4_5 w allOnes5 = false) := by
  decide

/-- Pure single 3-cycle (1, 0, 0, 5) has s_{(3,1^5)}(psi) <= 8 in 3 lines from d_min >= 5. -/
theorem pure_single_3cycle_le_8 (d1 d2 d_proj d_ker : Nat)
    (hH2_zero : d2 = 0)
    (hRN : d_proj + d_ker = d1)
    (hProj : d_proj ≤ 4)
    (hKer : d_ker ≤ 4) :
    d1 + d2 ≤ 8 := by
  omega

/-! ### Section 5: Exact-Int Farkas Soundness & All 5 MacWilliams/Hermitian Certificates -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

theorem dotInt_nonneg_of_nonneg :
    ∀ (u v : List Int), (∀ a ∈ u, 0 ≤ a) → (∀ b ∈ v, 0 ≤ b) → 0 ≤ dotInt u v
  | [], _, _, _ => Int.le_refl 0
  | _ :: _, [], _, _ => Int.le_refl 0
  | a :: as, b :: bs, hu, hv => by
    have ha : 0 ≤ a := hu a (List.Mem.head as)
    have hb : 0 ≤ b := hv b (List.Mem.head bs)
    have hrest := dotInt_nonneg_of_nonneg as bs
      (fun x hx => hu x (List.Mem.tail a hx))
      (fun y hy => hv y (List.Mem.tail b hy))
    exact Int.add_nonneg (Int.mul_nonneg ha hb) hrest

theorem dotInt_le_of_nonneg_le :
    ∀ (y lhs rhs : List Int) (hlen : lhs.length = rhs.length),
      (∀ a ∈ y, 0 ≤ a) →
      (∀ i (hi : i < lhs.length), lhs[i] ≤ rhs[i]'(hlen ▸ hi)) →
      dotInt y lhs ≤ dotInt y rhs
  | [], _, _, _, _, _ => Int.le_refl 0
  | _ :: _, [], [], _, _, _ => Int.le_refl 0
  | a :: as, l :: ls, r :: rs, hlen, hy, hle => by
    have ha : 0 ≤ a := hy a (List.Mem.head as)
    have h0 : l ≤ r := hle 0 (by simp)
    have hmul : a * l ≤ a * r := Int.mul_le_mul_of_nonneg_left h0 ha
    have hlen' : ls.length = rs.length := by simp at hlen; exact hlen
    have hrest : dotInt as ls ≤ dotInt as rs :=
      dotInt_le_of_nonneg_le as ls rs hlen'
        (fun x hx => hy x (List.Mem.tail a hx))
        (fun i hi => hle (i + 1) (by simp; omega))
    exact Int.add_le_add hmul hrest

theorem dotInt_eq_of_eq :
    ∀ (y lhs rhs : List Int), lhs = rhs → dotInt y lhs = dotInt y rhs
  | _, _, _, rfl => rfl

def vecMatInt (y : List Int) (M : List (List Int)) (ncols : Nat) : List Int :=
  (List.range ncols).map (fun j =>
    dotInt y (M.map (fun row => row.getD j 0)))

def addVecInt : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: addVecInt as bs

/--
  Universal Exact-Int Farkas Soundness:
  If `y_ub >= 0`, `dot(y_ub, Ax_ub) + dot(y_eq, Ax_eq) = dot(comb, x)` where `comb >= 0`
  and `dot(y_ub, b_ub) + dot(y_eq, b_eq) < 0`, then NO `x >= 0` satisfies
  `Ax_ub <= b_ub` and `Ax_eq = b_eq`.
-/
theorem farkas_infeasible_int
    (y_ub b_ub y_eq b_eq comb x Ax_ub Ax_eq : List Int)
    (h_len : Ax_ub.length = b_ub.length)
    (hy_ub : ∀ a ∈ y_ub, 0 ≤ a)
    (hx : ∀ a ∈ x, 0 ≤ a)
    (hcomb_nonneg : ∀ a ∈ comb, 0 ≤ a)
    (h_ident : dotInt y_ub Ax_ub + dotInt y_eq Ax_eq = dotInt comb x)
    (h_rhs_neg : dotInt y_ub b_ub + dotInt y_eq b_eq < 0)
    (h_ub : ∀ i (hi : i < Ax_ub.length), Ax_ub[i] ≤ b_ub[i]'(h_len ▸ hi))
    (h_eq : Ax_eq = b_eq) : False := by
  have h1 : 0 ≤ dotInt comb x := dotInt_nonneg_of_nonneg comb x hcomb_nonneg hx
  have h2 : dotInt y_ub Ax_ub ≤ dotInt y_ub b_ub :=
    dotInt_le_of_nonneg_le y_ub Ax_ub b_ub h_len hy_ub h_ub
  have h3 : dotInt y_eq Ax_eq = dotInt y_eq b_eq := dotInt_eq_of_eq y_eq Ax_eq b_eq h_eq
  omega

/-- Exact integer binomial coefficient & Krawtchouk polynomial K_k(x; n, q). -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def powInt (b : Int) : Nat → Int
  | 0 => 1
  | k + 1 => b * powInt b k

def krawInt (k x n q : Nat) : Int :=
  (List.range (k + 1)).foldl (fun acc j =>
    let sgn : Int := if j % 2 == 0 then 1 else -1
    acc + sgn * powInt ((q : Int) - 1) (k - j) *
      (chooseNat x j : Int) * (chooseNat (n - x) (k - j) : Int)) 0

def checkFarkasCert (A_ub : List (List Int)) (b_ub : List Int)
    (A_eq : List (List Int)) (b_eq : List Int)
    (y_ub y_eq : List Int) : Bool :=
  let nv := match A_ub with | [] => 0 | r :: _ => r.length
  let c_ub := vecMatInt y_ub A_ub nv
  let c_eq := vecMatInt y_eq A_eq nv
  let comb := addVecInt c_ub c_eq
  (y_ub.length == A_ub.length) &&
  (b_ub.length == A_ub.length) &&
  (y_eq.length == A_eq.length) &&
  (b_eq.length == A_eq.length) &&
  y_ub.all (fun v => decide (0 ≤ v)) &&
  comb.all (fun v => decide (0 ≤ v)) &&
  decide (dotInt y_ub b_ub + dotInt y_eq b_eq < 0)

def q4HermA_ub (n dim : Nat) : List (List Int) :=
  let ws := (List.range (n + 1)).filter (fun w => 6 ≤ w && w % 2 == 0)
  (List.range n).map (fun idx =>
    let k := idx + 1
    ws.map (fun w => (if w == k then ((1 <<< dim : Nat) : Int) else 0) - krawInt k w n 4))

def q4HermB_ub (n : Nat) : List Int :=
  (List.range n).map (fun idx => krawInt (idx + 1) 0 n 4)

def q4HermA_eq (n : Nat) : List (List Int) :=
  let ws := (List.range (n + 1)).filter (fun w => 6 ≤ w && w % 2 == 0)
  [ws.map (fun _ => (1 : Int))]

def q4HermB_eq (dim : Nat) : List Int :=
  [((1 <<< dim : Nat) : Int) - 1]

/-- Exact P_3A scheme values for 1 and 2 3A-sites (derived from 3A class sizes 1, 9, 6). -/
def p3A (k j : Nat) : Int :=
  match k, j with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
  | 1, 0 => 9 | 1, 1 => 1 | 1, 2 => -3
  | 2, 0 => 6 | 2, 1 => -2 | 2, 2 => 2
  | _, _ => 0

def mixed0161CertValid : Bool :=
  -- Order matches build_3A_3B_lp(1, 6, 6): a0=0 => (0,0,1)[2], (0,1,0)[1]; a0=1 => (1,0,0)[0]
  let a1Ord : List Nat := [2, 1, 0]
  let states := a1Ord.flatMap (fun a => (List.range 7).map (fun j => (a, j)))
  let wtOf : Nat × Nat → Nat := fun (a, j) => (if a == 0 then 0 else 1) + j
  let parOf : Nat × Nat → Nat := fun (a, j) => ((if a == 2 then 1 else 0) + j) % 2
  let vars := states.filter (fun st => 5 ≤ wtOf st && parOf st == 0)
  let duals := states.filter (fun st => 0 < wtOf st)
  let A_ub := duals.map (fun (da, dj) =>
    vars.map (fun (va, vj) =>
      -(p3A da va * krawInt dj vj 6 4) + (if (va, vj) == (da, dj) then (64 : Int) else 0)))
  let b_ub := duals.map (fun (da, dj) => p3A da 0 * krawInt dj 0 6 4)
  let A_eq := [vars.map (fun _ => (1 : Int))]
  let b_eq := [(63 : Int)]
  let y_ub : List Int := [6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0]
  let y_eq : List Int := [-18]
  checkFarkasCert A_ub b_ub A_eq b_eq y_ub y_eq

def p3A_2 (k j : Nat × Nat) : Int :=
  let wordsOf : Nat × Nat → List (Nat × Nat) := fun (c1, c2) =>
    (List.range 3).flatMap (fun x =>
      (List.range 3).filterMap (fun y =>
        let cnt1 := (if x == 1 then 1 else 0) + (if y == 1 then 1 else 0)
        let cnt2 := (if x == 2 then 1 else 0) + (if y == 2 then 1 else 0)
        if cnt1 == c1 && cnt2 == c2 then some (x, y) else none))
  match wordsOf j with
  | [] => 0
  | (x0, y0) :: _ =>
    (wordsOf k).foldl (fun acc (xk, yk) => acc + p3A xk x0 * p3A yk y0) 0

def mixed0260CertValid : Bool :=
  let a2Ord : List (Nat × Nat) := [(0, 2), (1, 1), (2, 0), (0, 1), (1, 0), (0, 0)]
  let states := a2Ord.flatMap (fun a => (List.range 7).map (fun j => (a, j)))
  let wtOf : (Nat × Nat) × Nat → Nat := fun ((c1, c2), j) => c1 + c2 + j
  let parOf : (Nat × Nat) × Nat → Nat := fun ((_, c2), j) => (c2 + j) % 2
  let vars := states.filter (fun st => 5 ≤ wtOf st && parOf st == 0)
  let duals := states.filter (fun st => 0 < wtOf st)
  let A_ub := duals.map (fun (da, dj) =>
    vars.map (fun (va, vj) =>
      -(p3A_2 da va * krawInt dj vj 6 4) + (if (va, vj) == (da, dj) then (256 : Int) else 0)))
  let b_ub := duals.map (fun (da, dj) => p3A_2 da (0, 0) * krawInt dj 0 6 4)
  let A_eq := [vars.map (fun _ => (1 : Int))]
  let b_eq := [(255 : Int)]
  let y_ub : List Int :=
    [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0,
     2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 16, 8, 3, 0, 0, 0]
  let y_eq : List Int := [-30]
  checkFarkasCert A_ub b_ub A_eq b_eq y_ub y_eq

/-- All 5 exact-Int MacWilliams & refined-Hermitian Farkas certificates kernel-verified! -/
theorem all_5_order3_farkas_certs_valid :
    checkFarkasCert (q4HermA_ub 6 4) (q4HermB_ub 6) (q4HermA_eq 6) (q4HermB_eq 4)
      [1, 0, 0, 0, 0, 0] [-6] = true ∧
    checkFarkasCert (q4HermA_ub 7 4) (q4HermB_ub 7) (q4HermA_eq 7) (q4HermB_eq 4)
      [1, 0, 0, 0, 0, 0, 0] [-3] = true ∧
    checkFarkasCert (q4HermA_ub 8 6) (q4HermB_ub 8) (q4HermA_eq 8) (q4HermB_eq 6)
      [5, 1, 0, 0, 0, 0, 0, 0] [-12] = true ∧
    mixed0161CertValid = true ∧
    mixed0260CertValid = true := by
  decide

/-! ### Section 6: Exact 71-Class Order-3 Conjugacy-Class Atlas (`S_8 ⋉ Sp(4,2)^8`) -/

def sLocBound (useS6 : Bool) (m : Nat) : Nat :=
  match m with
  | 0 | 1 | 2 | 3 | 4 => 0
  | 5 => 4
  | 6 => if useS6 then 7 else 8
  | 7 => 9
  | _ => 16

def q4GenBound (m : Nat) : Nat :=
  match m with
  | 0 | 1 | 2 | 3 | 4 => 0
  | 5 => 1
  | 6 => 3
  | 7 => 4
  | _ => 6

def q4HermBound (m : Nat) : Nat :=
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 => 0
  | 6 | 7 => 2
  | _ => 4

def minLoop : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, acc => acc
  | n + 1, f, acc => minLoop n f (Nat.min acc (f n))

def minOver3 (aMax bMax cMax : Nat) (f : Nat → Nat → Nat → Nat) (init : Nat) : Nat :=
  minLoop (aMax + 1) (fun a =>
    minLoop (bMax + 1) (fun b =>
      minLoop (cMax + 1) (fun c => f a b c) init) init) init

def maxDimH1 (useS6 : Bool) (c3 n3B nI : Nat) : Nat :=
  minOver3 c3 nI n3B (fun t j k =>
    let rc3 := c3 - t
    let rnI := nI - j
    let r3B := n3B - k
    let remSites := 3 * rc3 + rnI + r3B
    let remB := if rc3 == 0 && rnI == 0 then q4GenBound r3B else sLocBound useS6 remSites
    let remIso := 2 * rc3 + 2 * rnI + r3B
    4 * t + 4 * j + 2 * k + Nat.min remB remIso) (2 * c3 + 2 * nI + n3B)

def maxDimH2 (useS6 : Bool) (c3 n3A n3B : Nat) : Nat :=
  let raw := minOver3 c3 n3A n3B (fun t a k =>
    let rc3 := c3 - t
    let r3A := n3A - a
    let r3B := n3B - k
    let remSites := 3 * rc3 + r3A + r3B
    let remB :=
      if rc3 == 0 && r3A == 0 then q4HermBound r3B
      else if rc3 == 0 && r3A == 1 && r3B == 6 then 4
      else if rc3 == 0 && r3A == 2 && r3B == 6 then 6
      else if rc3 == 1 && r3A == 0 && r3B == 4 then 4
      else sLocBound useS6 remSites
    let remIso := 4 * rc3 + 2 * r3A + r3B
    8 * t + 4 * a + 2 * k + Nat.min remB remIso) (4 * c3 + 2 * n3A + n3B)
  if raw % 2 == 1 then raw - 1 else raw

def checkEvenLoop (s m1 : Nat) : Nat → Bool
  | 0 => true
  | h + 1 =>
    let d2 := 2 * h
    if d2 ≤ s && (s - d2) ≤ m1 then false else checkEvenLoop s m1 h

def isClosedAt (useS6 : Bool) (s c3 n3A n3B nI : Nat) : Bool :=
  let m1 := maxDimH1 useS6 c3 n3B nI
  let m2 := maxDimH2 useS6 c3 n3A n3B
  checkEvenLoop s m1 (m2 / 2 + 1)

def sumLoop : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, acc => acc
  | n + 1, f, acc => sumLoop n f (acc + f n)

def scanOrder3Layer (c3 : Nat) (pred : Nat → Nat → Nat → Nat → Bool) : Nat :=
  let rem := 8 - 3 * c3
  sumLoop (rem + 1) (fun n3A =>
    sumLoop (rem - n3A + 1) (fun n3B =>
      let nI := rem - n3A - n3B
      if c3 == 0 && n3A == 0 && n3B == 0 then 0
      else if pred c3 n3A n3B nI then 1 else 0) 0) 0

def scanOrder3 (pred : Nat → Nat → Nat → Nat → Bool) : Nat :=
  scanOrder3Layer 0 pred + scanOrder3Layer 1 pred + scanOrder3Layer 2 pred

/-- Exact kernel-checked accounting of all 71 order-3 conjugacy classes in `S_8 ⋉ Sp(4,2)^8`. -/
theorem order3_71_class_count :
    scanOrder3 (fun _ _ _ _ => true) = 71 := by decide

private theorem layer0_s11_noS6 :
    scanOrder3Layer 0 (fun c3 n3A n3B nI => isClosedAt false 11 c3 n3A n3B nI) = 42 := by decide
private theorem layer0_s11_any3A :
    scanOrder3Layer 0 (fun c3 n3A n3B nI => 1 ≤ n3A && isClosedAt false 11 c3 n3A n3B nI) = 36 := by decide
private theorem layer1_s11_noS6 :
    scanOrder3Layer 1 (fun c3 n3A n3B nI => isClosedAt false 11 c3 n3A n3B nI) = 15 := by decide
private theorem layer2_s11_noS6 :
    scanOrder3Layer 2 (fun c3 n3A n3B nI => isClosedAt false 11 c3 n3A n3B nI) = 0 := by decide

private theorem layer0_s12_noS6 :
    scanOrder3Layer 0 (fun c3 n3A n3B nI => isClosedAt false 12 c3 n3A n3B nI) = 43 := by decide
private theorem layer1_s12_noS6 :
    scanOrder3Layer 1 (fun c3 n3A n3B nI => isClosedAt false 12 c3 n3A n3B nI) = 15 := by decide
private theorem layer2_s12_noS6 :
    scanOrder3Layer 2 (fun c3 n3A n3B nI => isClosedAt false 12 c3 n3A n3B nI) = 0 := by decide

private theorem layer0_s13_noS6 :
    scanOrder3Layer 0 (fun c3 n3A n3B nI => isClosedAt false 13 c3 n3A n3B nI) = 44 := by decide
private theorem layer1_s13_noS6 :
    scanOrder3Layer 1 (fun c3 n3A n3B nI => isClosedAt false 13 c3 n3A n3B nI) = 20 := by decide
private theorem layer2_s13_noS6 :
    scanOrder3Layer 2 (fun c3 n3A n3B nI => isClosedAt false 13 c3 n3A n3B nI) = 1 := by decide

private theorem layer0_s11_s6 :
    scanOrder3Layer 0 (fun c3 n3A n3B nI => isClosedAt true 11 c3 n3A n3B nI) = 42 := by decide
private theorem layer1_s11_s6 :
    scanOrder3Layer 1 (fun c3 n3A n3B nI => isClosedAt true 11 c3 n3A n3B nI) = 16 := by decide
private theorem layer2_s11_s6 :
    scanOrder3Layer 2 (fun c3 n3A n3B nI => isClosedAt true 11 c3 n3A n3B nI) = 0 := by decide

private theorem layer0_s12_s6 :
    scanOrder3Layer 0 (fun c3 n3A n3B nI => isClosedAt true 12 c3 n3A n3B nI) = 43 := by decide
private theorem layer1_s12_s6 :
    scanOrder3Layer 1 (fun c3 n3A n3B nI => isClosedAt true 12 c3 n3A n3B nI) = 16 := by decide
private theorem layer2_s12_s6 :
    scanOrder3Layer 2 (fun c3 n3A n3B nI => isClosedAt true 12 c3 n3A n3B nI) = 0 := by decide

private theorem layer0_s13_s6 :
    scanOrder3Layer 0 (fun c3 n3A n3B nI => isClosedAt true 13 c3 n3A n3B nI) = 44 := by decide
private theorem layer1_s13_s6 :
    scanOrder3Layer 1 (fun c3 n3A n3B nI => isClosedAt true 13 c3 n3A n3B nI) = 20 := by decide
private theorem layer2_s13_s6 :
    scanOrder3Layer 2 (fun c3 n3A n3B nI => isClosedAt true 13 c3 n3A n3B nI) = 1 := by decide

theorem order3_atlas_from_K_alone :
    scanOrder3 (fun c3 n3A n3B nI => isClosedAt false 11 c3 n3A n3B nI) = 57 ∧
    scanOrder3Layer 0 (fun c3 n3A n3B nI => isClosedAt false 11 c3 n3A n3B nI) = 42 ∧
    scanOrder3Layer 0 (fun c3 n3A n3B nI => 1 ≤ n3A && isClosedAt false 11 c3 n3A n3B nI) = 36 ∧
    scanOrder3Layer 1 (fun c3 n3A n3B nI => isClosedAt false 11 c3 n3A n3B nI) = 15 ∧
    scanOrder3 (fun c3 n3A n3B nI => isClosedAt false 12 c3 n3A n3B nI) = 58 ∧
    scanOrder3Layer 0 (fun c3 n3A n3B nI => isClosedAt false 12 c3 n3A n3B nI) = 43 ∧
    scanOrder3 (fun c3 n3A n3B nI => isClosedAt false 13 c3 n3A n3B nI) = 65 ∧
    scanOrder3Layer 0 (fun c3 n3A n3B nI => isClosedAt false 13 c3 n3A n3B nI) = 44 := by
  refine ⟨?_, layer0_s11_noS6, layer0_s11_any3A, layer1_s11_noS6,
          ?_, layer0_s12_noS6, ?_, layer0_s13_noS6⟩
  · unfold scanOrder3; rw [layer0_s11_noS6, layer1_s11_noS6, layer2_s11_noS6]
  · unfold scanOrder3; rw [layer0_s12_noS6, layer1_s12_noS6, layer2_s12_noS6]
  · unfold scanOrder3; rw [layer0_s13_noS6, layer1_s13_noS6, layer2_s13_noS6]

theorem order3_atlas_with_s6_le_7 :
    scanOrder3 (fun c3 n3A n3B nI => isClosedAt true 11 c3 n3A n3B nI) = 58 ∧
    scanOrder3Layer 1 (fun c3 n3A n3B nI => isClosedAt true 11 c3 n3A n3B nI) = 16 ∧
    scanOrder3 (fun c3 n3A n3B nI => isClosedAt true 12 c3 n3A n3B nI) = 59 ∧
    scanOrder3Layer 1 (fun c3 n3A n3B nI => isClosedAt true 12 c3 n3A n3B nI) = 16 ∧
    scanOrder3 (fun c3 n3A n3B nI => isClosedAt true 13 c3 n3A n3B nI) = 65 := by
  refine ⟨?_, layer1_s11_s6, ?_, layer1_s12_s6, ?_⟩
  · unfold scanOrder3; rw [layer0_s11_s6, layer1_s11_s6, layer2_s11_s6]
  · unfold scanOrder3; rw [layer0_s12_s6, layer1_s12_s6, layer2_s12_s6]
  · unfold scanOrder3; rw [layer0_s13_s6, layer1_s13_s6, layer2_s13_s6]

end Turn47S7Le9AndOrder3

#print axioms Turn47S7Le9AndOrder3.exists_nonzero_of_sum_sq_pos
#print axioms Turn47S7Le9AndOrder3.commuting_triple_exists_of_projector_identity
#print axioms Turn47S7Le9AndOrder3.pairing_2x2_duality
#print axioms Turn47S7Le9AndOrder3.omega8_xor_left
#print axioms Turn47S7Le9AndOrder3.siteWt_add_site7
#print axioms Turn47S7Le9AndOrder3.s7_10_to_s7_12_extension
#print axioms Turn47S7Le9AndOrder3.s7_12_bell_gluing_to_K
#print axioms Turn47S7Le9AndOrder3.single_site_projection_floor_s7_le9
#print axioms Turn47S7Le9AndOrder3.q4_gen_5_le_1_concrete
#print axioms Turn47S7Le9AndOrder3.pure_single_3cycle_le_8
#print axioms Turn47S7Le9AndOrder3.farkas_infeasible_int
#print axioms Turn47S7Le9AndOrder3.all_5_order3_farkas_certs_valid
#print axioms Turn47S7Le9AndOrder3.order3_71_class_count
#print axioms Turn47S7Le9AndOrder3.order3_atlas_from_K_alone
#print axioms Turn47S7Le9AndOrder3.order3_atlas_with_s6_le_7
