import OMAStatements.S_mo_222116
import Mathlib

/-!
This is Urysohn's lemma for normal spaces, available in Mathlib as
`exists_continuous_zero_one_of_isClosed`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_222116.main := by
  exact fun _ _ _ _ _ hs ht hd => exists_continuous_zero_one_of_isClosed hs ht hd
