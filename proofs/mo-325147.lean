import OMAStatements.S_mo_325147
import Mathlib

/-!
If the target is empty and no move is possible, the sum is strictly below
the sum of the constant one function. Removing one pebble attains this bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_325147.main := by
  constructor
  · intro n c v h
    by_contra! hbad
    have hs : ∑ i, c i < ∑ _i : Fin n, (1 : ℕ) := by
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : i = v
        · subst i
          exact hbad.1.le
        · exact Nat.le_of_lt_succ (hbad.2 i hi)
      · exact ⟨v, Finset.mem_univ _, hbad.1⟩
    simp at hs
    exact hs.not_ge h
  · intro n v
    refine ⟨fun i => if i ∈ Finset.univ.erase v then 1 else 0, ?_, by simp, ?_⟩
    · rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun i => i ∈ Finset.univ.erase v) = Finset.univ.erase v := by
        ext i
        simp
      rw [he]
      simp [Finset.card_erase_of_mem]
    · intro u
      by_cases hu : u ∈ Finset.univ.erase v <;> simp [hu]
