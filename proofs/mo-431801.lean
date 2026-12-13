import OMAStatements.S_mo_431801
import Mathlib

/-!
Expand the quaternion coordinates. The scalar parts cancel
and the three imaginary coordinates give twice the cross product.
-/

open OMA.S_mo_431801 in
theorem OMA.solution : type_of% @OMA.S_mo_431801.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    simp only [Quaternion.re_sub, Quaternion.re_mul]
    ring
  · intro v
    refine ⟨rfl, ?_⟩
    funext i
    fin_cases i <;> rfl
  · intro q h
    ext
    · exact h.symm
    · rfl
    · rfl
    · rfl
  · intro c u v
    constructor
    · ext
      · exact (zero_add (0 : ℝ)).symm
      · rfl
      · rfl
      · rfl
    · ext
      · exact (mul_zero c).symm
      · rfl
      · rfl
      · rfl
  · intro u v
    rw [two_smul, cross_apply]
    ext
    · rw [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
      simp only [imQuat]
      ring
    · rw [Quaternion.imI_sub, Quaternion.imI_mul, Quaternion.imI_mul]
      simp [imQuat]
      ring
    · rw [Quaternion.imJ_sub, Quaternion.imJ_mul, Quaternion.imJ_mul]
      simp [imQuat]
      ring
    · rw [Quaternion.imK_sub, Quaternion.imK_mul, Quaternion.imK_mul]
      simp [imQuat]
      ring
