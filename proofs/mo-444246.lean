import OMAStatements.S_mo_444246
import Mathlib

/-!
All eleven claims are finite: the chords range over `Fin 6 × Fin 6` or `Fin 8 × Fin 8` and the faces over
the subsets of `Fin 9` or `Fin 8`. Each claim is decidable and is checked by evaluation in the kernel.
-/

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_444246.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
