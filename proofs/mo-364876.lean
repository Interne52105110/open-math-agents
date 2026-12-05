import OMAStatements.S_mo_364876
import Mathlib

/-!
Markov inequality on a finite sum: t * p i ≤ p i * X i on the set where t ≤ X i, and the
sum over that set is at most the full sum since every term p i * X i is nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω _ _ p X t hp hX _
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), t * p i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i :=
        Finset.sum_le_sum fun i hi => by
          rw [Finset.mem_filter] at hi
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hi.2 (hp i)
    _ ≤ ∑ i, p i * X i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => mul_nonneg (hp i) (hX i)
