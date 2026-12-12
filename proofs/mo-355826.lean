import OMAStatements.S_mo_355826
import Mathlib

/-!
Move the contracted indices to the innermost sums.
Both contractions yield the same Ricci sum after swapping indices.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355826.main := by
  intro n R1 R2 Ric T h1 h2
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  simp_rw [show ∀ k, (∑ j, ∑ p, R1 j k p j * T k p) =
      ∑ p, Ric p k * T k p from fun k => by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, h1]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm (f := fun k q => R2 j k k q * T q j)]
  simp_rw [← Finset.sum_mul, h2]
