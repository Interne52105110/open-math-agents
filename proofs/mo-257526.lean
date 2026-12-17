import OMAStatements.S_mo_257526
import Mathlib

/-!
Commutativity gives the inverse identity. Reflection sends every nonnegative index to a negative index.
-/

open OMA.S_mo_257526 in
theorem OMA.solution : type_of% @OMA.S_mo_257526.main := by
  intro K _
  constructor
  · intro z w h v
    congr 1
    grind
  · intro S p q H
    rintro ⟨s,i,hi⟩
    obtain ⟨hp,hq,e⟩ := H s
    rcases hi with h|h
    · apply h
      by_cases hn : i < 0
      · exact hp i hn
      rw [e]
      exact hq _ (by omega)
    · apply h
      by_cases hn : i < 0
      · exact hq i hn
      have hh := e (-1-i)
      rw [hp _ (by omega), show -1-(-1-i) = i by omega] at hh
      exact hh.symm
