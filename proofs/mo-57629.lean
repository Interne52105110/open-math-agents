import OMAStatements.S_mo_57629
import Mathlib

/-!
Swapping two inputs shows that each column position gives the same permutation sum. Sum over positions and cancel n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_57629.main := by
  intro n hn A
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have same (j : Fin n) : (∑ σ : Equiv.Perm (Fin n), A i (σ i)) =
      ∑ σ : Equiv.Perm (Fin n), A i (σ j) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ ?_
    intro σ
    simp
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  calc
    _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), A i (σ j) := by
      simp_rw [← same]
      simp
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ j : Fin n, A i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ (A i)
    _ = _ := by
      have hfac : n.factorial = n * (n - 1).factorial := by
        cases n with
        | zero => omega
        | succ m => exact Nat.factorial_succ m
      simp [Fintype.card_perm, hfac, mul_assoc]
