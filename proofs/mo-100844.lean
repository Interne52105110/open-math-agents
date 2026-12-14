import OMAStatements.S_mo_100844
import Mathlib

/-!
The transvection adds a multiple of row one to row zero, with the same
column operation on the right. The two extra Pfaffian terms cancel.
-/

open Matrix OMA.S_mo_100844 in
theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  dsimp only
  constructor
  · exact det_transvection_of_ne _ _ (by decide) _
  · simp [pf, skew, transvection, mul_apply, Fin.sum_univ_succ, one_apply, single_apply]
    ring
