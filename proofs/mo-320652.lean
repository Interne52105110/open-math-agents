import OMAStatements.S_mo_320652
import Mathlib

/-!
Rotation preserves squared length and gives a perpendicular vector.
Translation by one permutes the cyclic index set, cancelling the sums.
-/

theorem OMA.solution : type_of% @OMA.S_mo_320652.main := by
  intro m v e n
  have shift (f : Fin (m + 1) → ℝ) :
      ∑ i, (f (i + 1) - f i) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  refine ⟨?_, ?_, shift (fun i => (v i).2), ?_⟩
  · intro i
    dsimp [e, n]
    ring
  · intro i
    dsimp [e, n]
    ring
  · dsimp [n]
    rw [Finset.sum_neg_distrib, shift (fun i => (v i).1), neg_zero]
