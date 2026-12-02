import OMAStatements.S_mo_388726
import Mathlib

/-!
This is Rice's theorem as stated in Mathlib (`ComputablePred.rice`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_388726.main :=
  fun C h _ _ hf hg fC => ComputablePred.rice C h hf hg fC
