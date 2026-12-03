import OMAStatements.S_mo_206998
import Mathlib

/-!
The minimiser is `0`, and every product `0 * a i` has value `0`, so the left supremum is `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_206998.main := by
  intro p n _ a c
  refine le_trans (Finset.sup_le fun i _ => ?_) (Nat.zero_le _)
  exact le_of_eq (by
    unfold OMA.S_mo_206998.minimizer
    rw [zero_mul, ZMod.val_zero])
