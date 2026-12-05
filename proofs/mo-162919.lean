import OMAStatements.S_mo_162919
import Mathlib

/-!
The statement is false for `s = -1`. The function `v` would be continuous and nowhere zero on the
connected space `ℝ³`, so it would have a constant sign. But the last-but-one condition gives
`v (shift (-1) p) = -v p`, so `v` takes values of both signs, and by the intermediate value theorem
it vanishes somewhere.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162919.main) := by
  intro h
  obtain ⟨_, v, -, hv, -, -, -, hs, hne⟩ := h (-1) (Or.inr rfl)
  have h0 := hs 0
  rcases le_total (v 0) 0 with h1 | h1
  · obtain ⟨x, hx⟩ := intermediate_value_univ (0 : OMA.S_mo_162919.E)
      (OMA.S_mo_162919.shift (-1) 0) hv ⟨h1, by linarith⟩
    exact hne x hx
  · obtain ⟨x, hx⟩ := intermediate_value_univ (OMA.S_mo_162919.shift (-1) 0)
      (0 : OMA.S_mo_162919.E) hv ⟨by linarith, h1⟩
    exact hne x hx
