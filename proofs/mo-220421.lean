import OMAStatements.S_mo_220421
import Mathlib

/-!
Use the Vandermonde determinant formula and conjugate hg by g.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220421.main := by
  refine ⟨fun _ z => Matrix.det_vandermonde z,
    fun _ _ h => Matrix.det_vandermonde_ne_zero_iff.mpr h, ?_⟩
  intro G _ f hf g h
  simpa only [← mul_assoc, mul_inv_cancel_right] using hf g (h * g)
