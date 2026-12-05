import OMAStatements.S_mo_442862
import Mathlib

/-!
V has derivative zero everywhere, so it is constant, equal to V 0 = 0. Then Y has
derivative V = 0 everywhere, so Y is constant too.
-/

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV h0
  have hV0 : ∀ t, V t = 0 := fun t =>
    (is_const_of_deriv_eq_zero (fun s => (hV s).differentiableAt) (fun s => (hV s).deriv) t 0).trans
      (h0 0 le_rfl)
  refine ⟨hV0, fun s t => is_const_of_deriv_eq_zero (fun r => (hY r).differentiableAt)
    (fun r => ((hY r).deriv).trans (hV0 r)) s t⟩
