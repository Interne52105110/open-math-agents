import OMAStatements.S_mo_146966
import Mathlib

/-!
Apply the ultrafilter extension theorem to the proper filter.
-/

theorem OMA.solution : type_of% @OMA.S_mo_146966.main := by
  intro α f hf
  exact Ultrafilter.exists_le f
