import OMAStatements.S_mo_446319
import Mathlib

/-!
Take six points `0, …, 5` with levels `0, 1, 1, 2, 2, 3`, ordered by `a ≤ b` iff `a = b` or the
level of `a` is smaller than the level of `b`. Let `D = {4, 5}` and let `L` send `0, 1, 2, 4` to
`4` and `3, 5` to `5`; this is the least element of `D` above each point. For `x = 0 ≤ y = 3` the
candidates `z` between them with `L z = L x` are `0, 1, 2`, and each fails the last condition
with `u = 0` and `v` one of `1, 2` different from `z`. All checks are finite.
-/

set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_446319.main := by
  obtain ⟨lvl, hlvl⟩ : ∃ lvl : Fin 6 → ℕ, lvl = ![0, 1, 1, 2, 2, 3] := ⟨_, rfl⟩
  obtain ⟨ord, hord⟩ : ∃ ord : PartialOrder (Fin 6), ∀ a b : Fin 6,
      @LE.le (Fin 6) ord.toLE a b ↔ (a = b ∨ lvl a < lvl b) := by
    refine ⟨{ le := fun a b => a = b ∨ lvl a < lvl b
              lt := fun a b => (a = b ∨ lvl a < lvl b) ∧ ¬ (b = a ∨ lvl b < lvl a)
              lt_iff_le_not_ge := fun _ _ => Iff.rfl
              le_refl := fun a => Or.inl rfl
              le_trans := ?_
              le_antisymm := ?_ }, fun a b => Iff.rfl⟩
    · intro a b c hab hbc
      rcases hab with rfl | h1
      · exact hbc
      · rcases hbc with rfl | h2
        · exact Or.inr h1
        · exact Or.inr (lt_trans h1 h2)
    · intro a b hab hba
      rcases hab with h | h1
      · exact h
      · rcases hba with h | h2
        · exact h.symm
        · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  subst hlvl
  refine ⟨Fin 6, ord, {p | p = 4 ∨ p = 5}, ![4, 4, 4, 5, 4, 5], ?_, 0, 3, ?_⟩
  · simp only [hord]
    decide
  · simp only [hord]
    decide
