import OMAStatements.S_mo_16655
import Mathlib

/-! The Gram volume of a square matrix is the absolute value of its determinant, which is
multiplicative; the nonlinear identity is the change of variables formula of Mathlib. -/

theorem OMA.solution : type_of% @OMA.S_mo_16655.main := by
  refine ⟨?_, ?_⟩
  · intro n _ _ A B
    have key : ∀ X : Matrix n n ℝ, OMA.S_mo_16655.gramVolume X = |Matrix.det X| := by
      intro X
      unfold OMA.S_mo_16655.gramVolume
      rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
    rw [key, key, Matrix.det_mul, abs_mul]
  · intro n _ _ s f f' g hs hf' hf
    exact MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
      hs hf' hf g
