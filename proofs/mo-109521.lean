import OMAStatements.S_mo_109521
import Mathlib

/-!
Apply the transcendence theorem for Liouville numbers in bases at least two.
-/

theorem OMA.solution : type_of% @OMA.S_mo_109521.main := by
  intro m hm
  exact transcendental_liouvilleNumber hm
