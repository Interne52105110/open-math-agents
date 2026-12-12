import OMAStatements.S_mo_187855
import Mathlib

/-!
Differentiate both products and cancel their common middle term.
The differential equations give the last identity by elimination.
-/

open OMA.S_mo_187855 in
theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  intro f g x hf hg hff hgg
  have hd : deriv (wronskian f g) x =
      f x * deriv (deriv g) x - deriv (deriv f) x * g x := by
    refine ((hf.hasDerivAt.mul hgg.hasDerivAt).sub
      (hff.hasDerivAt.mul hg.hasDerivAt)).deriv.trans ?_
    ring
  refine ⟨?_, ?_, hd, ?_⟩
  · unfold wronskian
    ring
  · unfold wronskian
    ring
  · intro p q h₁ h₂
    rw [hd]
    unfold wronskian
    linear_combination f x * h₂ - g x * h₁
