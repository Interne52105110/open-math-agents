import OMAStatements.S_mo_471718
import Mathlib

/-!
The inverse function theorem of Mathlib: the local inverse built from a strict derivative that is a continuous linear equivalence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_471718.main :=
  fun _ f f' a hf => ⟨hf.localInverse f f' a, hf.eventually_left_inverse, hf.eventually_right_inverse⟩
