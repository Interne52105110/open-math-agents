import OMAStatements.S_mo_248806
import Mathlib

/-!
For k = 1 the number 1 appears twice in [1,1]. For k ≥ 2 the smaller number 1 appears
exactly once in [k,1], so k does not win. The three-player facts are finite computations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  dsimp only
  refine ⟨fun k hk h => ?_, fun h => ?_, ⟨by decide, fun b hb => ?_⟩⟩
  · rcases Nat.lt_or_ge 1 k with hk1 | hk1
    · exact h.2 1 hk1 (by simp [Nat.ne_of_gt hk1])
    · have : k = 1 := by omega
      subst this
      exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · interval_cases b <;> decide
