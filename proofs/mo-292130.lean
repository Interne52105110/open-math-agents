import OMAStatements.S_mo_292130
import Mathlib

/-!
Apply the defining maximality property of dimension at most one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_292130.main := by
  intro R _ _ p hp hn
  exact Ring.DimensionLEOne.maximalOfPrime hn hp
