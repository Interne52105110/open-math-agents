import OMAStatements.S_mo_86859
import Mathlib

/-!
This is the characterization of two-colorable graphs by the parity of closed walks, which is in
Mathlib as `SimpleGraph.two_colorable_iff_forall_loop_even`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_86859.main := by
  intro V G
  exact SimpleGraph.two_colorable_iff_forall_loop_even
