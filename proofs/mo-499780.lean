import OMAStatements.S_mo_499780
import Mathlib

/-!
Norms recover the radius, and normalization recovers the direction away
from zero. The real inner product identity gives the distance formula.
-/

open OMA.S_mo_499780 in
theorem OMA.solution : type_of% @OMA.S_mo_499780.main := by
  intro n hn
  have rad (x : Sphere n) (r : {a : ℝ // 0 ≤ a}) : ‖r.val • x.val‖ = r.val := by
    rw [norm_smul, x.property, mul_one, Real.norm_eq_abs, abs_of_nonneg r.property]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    rintro ⟨x, r⟩ ⟨y, s⟩ h
    change r.val • x.val = s.val • y.val at h
    have e := congrArg norm h
    rw [rad, rad] at e
    obtain rfl : r = s := Subtype.ext e
    apply Quotient.sound
    by_cases hz : r.val = 0
    · exact Or.inr ⟨hz, hz⟩
    · have he := congrArg (fun z : EuclideanSpace ℝ (Fin n) => r.val⁻¹ • z) h
      have hxy : x = y := Subtype.ext (by simpa only [inv_smul_smul₀ hz] using he)
      subst y
      exact Or.inl rfl
  · intro x
    by_cases hx : x = 0
    · subst x
      exact ⟨Quotient.mk (coneSetoid n)
        (⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩, ⟨0, le_rfl⟩),
        zero_smul ℝ _⟩
    · have h := norm_ne_zero_iff.mpr hx
      refine ⟨Quotient.mk (coneSetoid n)
        (⟨‖x‖⁻¹ • x, ?_⟩, ⟨‖x‖, norm_nonneg _⟩), smul_inv_smul₀ h x⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h]
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    rintro ⟨x, r⟩ ⟨y, s⟩
    have h := abs_real_inner_le_norm x.val y.val
    rw [x.property, y.property, mul_one, abs_le] at h
    change dist (r.val • x.val) (s.val • y.val) =
      Real.sqrt (r.val ^ 2 + s.val ^ 2 - 2 * r.val * s.val *
        Real.cos (Real.arccos (@inner ℝ _ _ x.val y.val)))
    rw [Real.cos_arccos h.1 h.2, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
      norm_sub_sq_real, rad, rad, real_inner_smul_left, real_inner_smul_right]
    congr 1
    ring
