import OMAStatements.S_mo_187535
import Mathlib

/-!
The two mixed laws are direct unfoldings of the definitions. For the counterexample on Bool take
rho a c := (c = true), sigma c d := (d = true), tau d b := (d = false): then
rho o (sigma star tau) holds at (true, true) but (rho o sigma) star (rho o tau) fails at d = false.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  refine ⟨fun X ρ σ τ => ⟨?_, ?_⟩, ?_⟩
  · rintro a b ⟨c, hc, h⟩ d
    rcases h d with h1 | h1
    · exact Or.inl ⟨c, hc, h1⟩
    · exact Or.inr h1
  · rintro a b ⟨c, h, hc⟩ d
    rcases h d with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨c, h1, hc⟩
  · refine ⟨fun _ c => c = true, fun _ d => d = true, fun d _ => d = false, fun h => ?_⟩
    have h1 := h true true ⟨true, rfl, fun d => by cases d <;> simp⟩ false
    rcases h1 with ⟨c, _, h2⟩ | ⟨c, hc, h2⟩
    · exact Bool.false_ne_true h2
    · exact Bool.false_ne_true (h2.symm.trans hc)
