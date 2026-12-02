import OMAStatements.S_mo_500618
import Mathlib

/-!
The maximum modulus principle on a bounded set (`Complex.norm_le_of_forall_mem_frontier_norm_le`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_500618.main :=
  fun _ _ hU hd _ hC _ hz => Complex.norm_le_of_forall_mem_frontier_norm_le hU hd hC hz
