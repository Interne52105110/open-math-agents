import OMAStatements.S_mo_92112
import Mathlib

/-!
Over a prime residue field, cancelling a nonzero common factor
would contradict the distinctness of the two arguments.
-/

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst he
  let _ : Fact p.Prime := ⟨hp⟩
  subst t
  have hs : s = 0 := by
    by_contra hn
    exact hxy (mul_left_cancel₀ hn he)
  exact ⟨hs, hs⟩
