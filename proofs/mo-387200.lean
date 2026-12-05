import OMAStatements.S_mo_387200
import Mathlib

/-!
This is exactly the Jordan-Chevalley decomposition of Mathlib
(`Module.End.exists_isNilpotent_isSemisimple`), valid over any perfect field for an
endomorphism of a finite-dimensional space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_387200.main := by
  intro K V _ _ _ _ _ f
  exact Module.End.exists_isNilpotent_isSemisimple (f := f)
