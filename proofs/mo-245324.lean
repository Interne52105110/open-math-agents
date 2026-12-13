import OMAStatements.S_mo_245324
import Mathlib

/-!
Expand the products using the involution relation.
Distribute scalar multiplication and collect coefficients in the complex module.
-/

theorem OMA.solution : type_of% @OMA.S_mo_245324.main := by
  intro A _ _ _ _ F hF h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one, h]
    module
  · rw [smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, mul_sub, mul_one, h]
    module
  · simp [star_smul, hF]
  · simp [star_smul, hF]
  · module
  · rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_sub, mul_one, h]
    module
  · rw [smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, mul_add, mul_one, h]
    module
  · module
  · intro a
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, sub_mul, mul_add, mul_sub,
      one_mul, mul_one]
    module
