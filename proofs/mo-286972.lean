import OMAStatements.S_mo_286972
import Mathlib

/-!
Move the adjoints across the inner products. Bound each summand by the
product of norms and apply finite Cauchy–Schwarz.
-/

open OMA.S_mo_286972 in
theorem OMA.solution : type_of% @OMA.S_mo_286972.main := by
  intro U H _ _ _ _ _ _ n A x y
  let z := fun i => A i (x i)
  have bound : (∑ i, |inner ℝ (z i) (y i)|) ^ 2 ≤ quadVar z * quadVar y := by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖z i‖) (fun i => ‖y i‖))
    apply pow_le_pow_left₀ (by positivity)
    exact Finset.sum_le_sum fun i _ => abs_real_inner_le_norm (z i) (y i)
  refine ⟨?_, ?_, bound, ?_⟩
  · simp only [quadCovar, ContinuousLinearMap.adjoint_inner_right]
  · intro a b
    simp only [ContinuousLinearMap.adjoint_inner_right]
  · exact le_trans (pow_le_pow_left₀ (abs_nonneg _)
      (Finset.abs_sum_le_sum_abs (fun i => inner ℝ (z i) (y i)) Finset.univ) 2) bound
