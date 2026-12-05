import OMAStatements.S_mo_450773
import Mathlib

/-!
For x nonzero, b x is nonzero since b is a linear equivalence, so the map y ↦ a (b x * c y) is the
composite of the bijections c, left multiplication by b x, and a. The right case is symmetric.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hl hr
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hbx : b x ≠ 0 := (LinearEquiv.map_ne_zero_iff b).mpr hx
    exact a.bijective.comp ((hl _ hbx).comp c.bijective)
  · have hcy : c y ≠ 0 := (LinearEquiv.map_ne_zero_iff c).mpr hy
    exact a.bijective.comp ((hr _ hcy).comp b.bijective)
