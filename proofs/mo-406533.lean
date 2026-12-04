import OMAStatements.S_mo_406533
import Mathlib

/-!
`z` is in the spectrum of `L + D` iff `det (z • 1 - L - D) = 0`. The matrix `z • 1 - L - D`
differs from `P = z • 1 - L` only in row `a`, by `-s` times the unit row, so by linearity of the
determinant in that row its determinant is `det P - s * det (P with row a replaced by e_a)`,
and the last determinant is the cofactor `adjugate P a a`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ _ a s z
  dsimp only
  generalize OMA.S_mo_406533.lattice N = L
  have key : z • (1 : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) - (L + Matrix.single a a s) =
      (z • 1 - L).updateRow a ((z • 1 - L) a + (-s) • Pi.single a 1) := by
    ext i j
    rw [Matrix.updateRow_apply]
    by_cases hi : i = a
    · rw [if_pos hi, hi]
      have hs : Matrix.single a a s a j = s * (Pi.single a 1 : ZMod N × ZMod N → ℝ) j := by
        by_cases hj : j = a
        · rw [hj, Matrix.single_apply_same, Pi.single_eq_same, mul_one]
        · rw [Matrix.single_apply_of_col_ne a a (Ne.symm hj) s, Pi.single_eq_of_ne hj, mul_zero]
      rw [Matrix.sub_apply, Matrix.add_apply, Pi.add_apply, Matrix.sub_apply, Pi.smul_apply,
        smul_eq_mul, hs]
      ring
    · rw [if_neg hi, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.single_apply_of_row_ne (Ne.symm hi), add_zero]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, key, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, Matrix.adjugate_apply, neg_mul, ← sub_eq_add_neg]
