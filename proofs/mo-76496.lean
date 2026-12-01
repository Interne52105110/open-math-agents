import OMAStatements.S_mo_76496
import Mathlib

/-!
The cofinite filter on `ℕ` is proper, so some ultrafilter refines it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76496.main :=
  Ultrafilter.exists_le Filter.cofinite
