import OMAStatements.S_mo_309597
import Mathlib

/-!
Two windows of length k agree by finiteness. Strong induction
propagates their equality by the recurrence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309597.main := by
  intro m k _ _ c a ha
  let w : ℕ → Fin k → ZMod m := fun n i => a (n + i.val)
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite w
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm he.symm (by omega)
  refine ⟨i, j - i, by omega, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n < i + k
    · have e := congrFun he ⟨n - i, by omega⟩
      change a (i + (n - i)) = a (j + (n - i)) at e
      rw [show i + (n - i) = n by omega, show j + (n - i) = n + (j - i) by omega] at e
      exact e.symm
    · have e := ha (n - k)
      rw [show n - k + k = n by omega] at e
      rw [show n + (j - i) = (n - k + (j - i)) + k by omega, ha,
        e]
      apply Finset.sum_congr rfl
      intro t _
      rw [show n - k + (j - i) + t.val = n - k + t.val + (j - i) by omega,
        ih _ (by omega) (by omega)]
