import OMAStatements.S_mo_454573
import Mathlib

/-!
The chain rule gives a function identity. Differentiating its negative yields the second cancellation.
-/

open OMA.S_mo_454573 in
theorem OMA.solution : type_of% @OMA.S_mo_454573.main := by
  intro V hV _
  have h : deriv (gibbs V) = -(fun t => gibbs V t * deriv V t) := by
    funext x
    change deriv (fun t => Real.exp (-V t)) x = -(Real.exp (-V x) * deriv V x)
    simpa only [Pi.neg_apply, mul_neg] using ((hV x).hasDerivAt.neg.exp).deriv
  rw [h]
  exact ⟨fun x => add_neg_cancel _, fun x => by rw [deriv.neg, add_neg_cancel]⟩
