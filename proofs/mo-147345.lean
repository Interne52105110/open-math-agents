import OMAStatements.S_mo_147345
import Mathlib

/-!
Differentiate the finite sum and exchange the two sums. Each column contributes zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_147345.main := by
  intro n H p hc hd he t
  have h (x : ℝ) : HasDerivAt (fun y => ∑ i, p y i) 0 x := by
    have hsum : ∑ i, deriv (fun y => p y i) x = 0 := by
      simp only [he, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hc]
    rw [← hsum]
    exact HasDerivAt.fun_sum (A := fun i y => p y i) fun i _ => (hd i x).hasDerivAt
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t 0
