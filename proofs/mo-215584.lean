import OMAStatements.S_mo_215584
import Mathlib

/-!
Direct instance of the Krein-Milman theorem of Mathlib (`closure_convexHull_extremePoints`):
Euclidean space is a locally convex Hausdorff real vector space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215584.main := by
  intro _ _ hK hc
  exact closure_convexHull_extremePoints hK hc
