import OMAStatements.S_mo_98434
import Mathlib

/-!
Evaluate the characteristic polynomial as a determinant of `z • 1 - M`. Entrywise, the
Fourier sum on the right is the inverse DFT of the DFT of `a`, hence equals `a (j - i)`,
so both matrices coincide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_98434.main := by
  intro n _ a d C lambda _ _ z
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  have key : (n : ℂ)⁻¹ * ∑ k : ZMod n, ZMod.stdAddChar (k * (j - i)) * lambda k
      = (a (j - i) : ℂ) := by
    have h := ZMod.invDFT_apply lambda (j - i)
    simp only [smul_eq_mul] at h
    rw [← h]
    simp only [lambda, LinearEquiv.symm_apply_apply]
  rw [Matrix.of_apply, key]
  have hC : C i j = a (j - i) := rfl
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, hC]
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · rw [Complex.ofReal_add]
    ring
  · rw [Complex.ofReal_add, Complex.ofReal_zero]
    ring
