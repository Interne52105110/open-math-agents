import OMAStatements.S_mo_426670
import Mathlib

/-!
The normal equation kills the preconditioned residual at the solution.
The error thus evolves by a matrix whose absolute row sums are bounded by q.
-/

open OMA.S_mo_426670 Matrix Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_426670.main := by
  intro m n k A S U V B _ P q hq hlt hr y x hx z hz C hc h0
  have hp : P *ᵥ (y - A *ᵥ x) = 0 := by
    dsimp only [P, precond]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero]
  rw [mulVec_sub] at hp
  have he (r : ℕ) : z (r+1) - x = (1 - P * A) *ᵥ (z r - x) := by
    rw [hz, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub,
      mulVec_sub A, mulVec_sub, sub_eq_zero.mp hp]
    abel
  have bound : ∀ r i, |z r i - x i| ≤ q ^ r * C := by
    intro r
    induction r with
    | zero => simpa using h0
    | succ r ih =>
      intro i
      let M := 1 - P * A
      rw [← Pi.sub_apply, he, mulVec_apply_eq_sum]
      calc
        _ ≤ ∑ j, |M i j * (z r - x) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |M i j| * (q ^ r * C) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)
        _ ≤ q * (q ^ r * C) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hr i) (by positivity)
        _ = _ := by rw [pow_succ', mul_assoc]
  refine ⟨bound, tendsto_pi_nhds.mpr fun i => ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply squeeze_zero (fun r => abs_nonneg _) (fun r => bound r i)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).mul_const C
