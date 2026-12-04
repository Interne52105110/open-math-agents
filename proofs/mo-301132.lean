import OMAStatements.S_mo_301132
import Mathlib

/-!
If `c` is constant near `x` its derivative at `x` is zero, so the range is trivial. The derivative
of the identity is the identity, with full range. The last part is the chain rule together with
the formula for the range of a composition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301132.main := by
  intro E M P _ _ _ _ _ _ _ _ _ c x hc
  refine ⟨fun m hm => ?_, ?_, fun g p hg hgp => ?_⟩
  · have h1 : HasFDerivAt c (0 : E →L[ℝ] M) x :=
      (hasFDerivAt_const m x).congr_of_eventuallyEq hm
    rw [h1.fderiv]
    exact LinearMap.range_zero
  · rw [fderiv_id]
    exact LinearMap.range_id
  · subst hgp
    rw [fderiv_comp p hc hg]
    exact LinearMap.range_comp (fderiv ℝ g p).toLinearMap (fderiv ℝ c (g p)).toLinearMap
