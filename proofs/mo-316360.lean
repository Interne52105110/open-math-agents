import OMAStatements.S_mo_316360
import Mathlib

/-!
(1) In characteristic two, g^2 = 1 gives (g - 1)^2 = g^2 - 2 g + 1 = 0, so g = 1 in a field.
(2) In the dual numbers over ZMod 2, x = 1 + e satisfies x * x = 1 + 2 e = 1, so x is a unit
with x^2 = 1, and x is not 1 since its second component is 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316360.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ g
    constructor
    · intro h
      have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
      have h3 : ((g : K) - 1) ^ 2 = 0 := by linear_combination h + (1 - (g : K)) * h2
      have h4 : (g : K) - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h3
      exact Units.ext (by rw [Units.val_one]; exact sub_eq_zero.mp h4)
    · rintro rfl
      simp
  · refine ⟨⟨TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1, TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1,
      ?_, ?_⟩, ?_, ?_⟩
    · ext <;> decide
    · ext <;> decide
    · ext <;> decide
    · intro h
      have h' := congrArg
        (fun u : (TrivSqZeroExt (ZMod 2) (ZMod 2))ˣ => (u : TrivSqZeroExt (ZMod 2) (ZMod 2)).snd) h
      exact absurd h' (by decide)
