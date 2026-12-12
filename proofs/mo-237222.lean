import OMAStatements.S_mo_237222
import Mathlib

/-!
Polynomial evaluation is continuous. Affine evaluations preserve convex combinations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237222.main := by
  intro n k f V
  constructor
  · unfold V
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (MvPolynomial.continuous_eval (f i))
  · intro h x hx y hy u v hu hv huv i
    obtain ⟨c, a, hi⟩ := h i
    have e : MvPolynomial.eval (u • x + v • y) (f i) =
        u * MvPolynomial.eval x (f i) + v * MvPolynomial.eval y (f i) := by
      simp only [hi, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      have swap (t s w : ℝ) : t * (s * w) = s * (t * w) := mul_left_comm _ _ _
      have su (j : Fin n) := swap (a j) u (x j)
      have sv (j : Fin n) := swap (a j) v (y j)
      simp_rw [su, sv]
      linear_combination -c * huv
    rw [e]
    exact add_nonneg (mul_nonneg hu (hx i)) (mul_nonneg hv (hy i))
