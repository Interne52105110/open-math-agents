import OMAStatements.S_mo_291318
import Mathlib

/-!
The Hermitian square is invariant under U. Scaling a vector of nonzero
Hermitian square preserves it only for scalars of norm one.
Apply this also to a kernel vector of the singular matrix.
-/

open Matrix in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_291318.main := by
  intro n U hU
  have iso (v : Fin n → ℂ) : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  have scale (a : ℂ) (v : Fin n → ℂ) (hv : star v ⬝ᵥ v ≠ 0)
      (h : star (a • v) ⬝ᵥ (a • v) = star v ⬝ᵥ v) : ‖a‖ = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc] at h
    have ha := mul_right_cancel₀ hv (h.trans (one_mul _).symm)
    have hn := congrArg norm ha
    rw [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg a]
  constructor
  · intro a v hv he
    apply scale a v (mt dotProduct_star_self_eq_zero.mp hv)
    rw [← he, iso]
  · intro z hz
    obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at he
    apply scale z (U *ᵥ v)
    · rw [iso]
      exact mt dotProduct_star_self_eq_zero.mp hv
    · rw [← he, iso]
