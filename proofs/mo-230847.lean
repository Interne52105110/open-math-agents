import OMAStatements.S_mo_230847
import Mathlib

/-!
The 2 by 2 determinant is z * conj z + w * conj w = normSq z + normSq w. If z or w is nonzero, this
real number is positive, hence its complex cast is nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hd : Matrix.det (OMA.S_mo_230847.Q z w) =
      ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    rw [OMA.S_mo_230847.Q, Matrix.det_fin_two_of, Complex.ofReal_add, ← Complex.mul_conj,
      ← Complex.mul_conj]
    ring
  refine ⟨hd, fun h => ?_⟩
  rw [hd, Ne, Complex.ofReal_eq_zero]
  rcases h with h | h
  · exact (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg w)).ne'
  · exact (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (Complex.normSq_pos.mpr h)).ne'
