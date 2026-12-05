import OMAStatements.S_mo_307230
import Mathlib

/-!
The star projection is self-adjoint and fixes vectors of K, so for v in K the inner
product of the projection of u with v equals the inner product of u with v.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H _ _ K _ u F hF v hv
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv]
  exact hF v hv
