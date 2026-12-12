import OMAStatements.S_mo_132221
import Mathlib

/-!
Apply the probability integral bound and linearity to the pullbacks along the action.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_132221.main := by
  intro G X _ P _ act
  unfold OMA.S_mo_132221.transferOp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c x
    simp
  · intro f hf x
    exact integral_nonneg fun g => hf (act g x)
  · intro f C _ hf x
    rw [← Real.norm_eq_abs]
    have h : ∀ᵐ g ∂P, ‖f (act g x)‖ ≤ C :=
      Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hf _
    simpa using norm_integral_le_of_norm_le_const h
  · intro f g a b x hf hg
    rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]
