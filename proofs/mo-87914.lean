import OMAStatements.S_mo_87914
import Mathlib

/-!
With f = g^2 + h^2 we get f - g^2 = h^2, whose square root is |h|, and h is either |h| or -|h|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  subst hf
  refine ⟨by positivity, by linarith [sq_nonneg h], ?_⟩
  have e : g ^ 2 + h ^ 2 - g ^ 2 = h ^ 2 := by ring
  rw [e, Real.sqrt_sq_eq_abs]
  rcases abs_choice h with e' | e'
  · left
    linarith
  · right
    linarith
