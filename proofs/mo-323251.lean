import OMAStatements.S_mo_323251
import Mathlib

/-!
With both functions equal to the identity, the second covariant
derivative is negative identity, whose derivative at zero is nonzero.
-/

open OMA.S_mo_323251 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323251.main) := by
  intro h
  have e := h id id differentiable_id rfl differentiable_id
    (by simp) (by simp)
  have h2 : covDeriv2 id id = fun x : ℝ => -x := by
    funext x
    unfold covDeriv2 covDeriv1
    simp
  have hn : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  unfold covDeriv3 at e
  rw [h2, hn.deriv] at e
  norm_num at e
