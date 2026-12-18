import OMAStatements.S_mo_441604
import Mathlib

/-!
Each conjunct is a field identity (in a `Lean.Grind.Field`, so `grind` does the algebra).
The unique solution of the linear relation is obtained by dividing by `a*a-1`, which is
nonzero; the centralizer equations give `e*(a*a-1)=0`, `f*(a*a-1)=0` and `(1+1)*h=0`.
The last conjunct is a numeral comparison.
-/

open OMA.S_mo_441604 in
theorem OMA.solution : type_of% @OMA.S_mo_441604.main := by
  intro K _ a ha hD h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b x y z
    simp only [act, ab]
    grind
  · intro b c d x z w
    refine ⟨-((1-b*b)*x + ab c d z w) * (a*a-1)⁻¹, ?_, ?_⟩
    · simp only [ab]
      grind
    · intro r hr
      simp only [ab] at hr ⊢
      grind
  · intro t u v ht
    grind
  · simp only [ab]
    grind
  · simp only [ab]
    grind
  · intro h e f he hf hh
    grind
  · decide
