import OMAStatements.S_mo_402538
import Mathlib

/-!
Adding x to the selected set can only decrease the distance from y, and the distance from y to the
selected set is at most that of x by the choice of x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro X _ pool selected hs x y hy hx
  exact le_trans (Metric.infDist_le_infDist_of_subset (Set.subset_insert x selected) hs) (hx y hy)
