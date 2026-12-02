import OMAStatements.S_arxiv_2312_06023
import Mathlib

/-!
Skew-Hermitian means B i j = -conj (B j i) pointwise. Since fourier (-k) = conj (fourier k),
the k-th coefficient of the (i, j) entry equals minus the conjugate of the (-k)-th coefficient
of the (j, i) entry. For m < k we have -k < -m, so that coefficient vanishes by hypothesis.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06023.main := by
  intro X n m B _ hB hlow x k i j hk
  rcases hk with hk | hk
  · exact hlow x k i j hk
  · have hentry : ∀ t, B x t i j = -(starRingEnd ℂ) (B x t j i) := by
      intro t
      have h1 := congrFun (congrFun (hB x t) j) i
      rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at h1
      rw [← star_star (B x t i j), h1, star_neg, starRingEnd_apply]
    have hcoef : OMA.S_arxiv_2312_06023.coefficient B x k i j =
        -(starRingEnd ℂ) (OMA.S_arxiv_2312_06023.coefficient B x (-k) j i) := by
      unfold OMA.S_arxiv_2312_06023.coefficient fourierCoeff
      rw [← integral_conj, ← integral_neg]
      congr 1
      funext t
      show fourier (-k) t • B x t i j = -(starRingEnd ℂ) (fourier (-(-k)) t • B x t j i)
      rw [hentry t, neg_neg, fourier_neg, smul_eq_mul, smul_eq_mul, map_mul, mul_neg]
    rw [hcoef, hlow x (-k) j i (by omega), map_zero, neg_zero]
