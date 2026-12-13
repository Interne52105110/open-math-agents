import OMAStatements.S_mo_43774
import Mathlib

/-!
Evaluate both finite lattice counts at each of the twenty indices.
The kernel checks the resulting list equality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_43774.main := by
  decide +kernel
