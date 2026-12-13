import OMAStatements.S_mo_392144
import Mathlib

/-!
Compute the inverse triangular matrix by checking a left inverse.
Substitute the two distance formulas and clear positive denominators.
-/

open UpperHalfPlane OMA.S_mo_392144 in
theorem OMA.solution : type_of% @OMA.S_mo_392144.main := by
  intro z w
  have hw := w.im_pos
  have hz := z.im_pos
  constructor
  · rw [cosh_dist, Complex.dist_eq]
    field_simp
    ring
  · have hi : (matOfUpper w)⁻¹ = !![w.im⁻¹, -w.re / w.im; 0, 1] := by
      apply Matrix.inv_eq_left_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matOfUpper, Matrix.mul_apply, Fin.sum_univ_two, hw.ne',
          div_eq_mul_inv, mul_comm]
    rw [hi, cosh_dist']
    simp [frobNormSq, matOfUpper, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
