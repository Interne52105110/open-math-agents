import OMAStatements.S_mo_373923
import Mathlib

/-!
The statement is false as formalised: the unit ideal has height `⊤`, so every natural number
`h` satisfies `h < height ⊤`. In the field `ℚ` (a regular local ring) the only prime ideal is
`⊥`, of height `0`, so no prime ideal of height `1` exists.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373923.main) := by
  intro H
  obtain ⟨P, hP, hh, -⟩ := H ℚ ⊤ 1 (by simp)
  have hb : P = ⊥ := Ideal.eq_bot_of_prime P
  rw [hb, Ideal.height_bot] at hh
  simp at hh
