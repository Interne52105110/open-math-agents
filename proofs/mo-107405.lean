import OMAStatements.S_mo_107405
import Mathlib

/-!
Degreewise epimorphisms give an epimorphism (`HomologicalComplex.epi_of_epi_f`); conversely
an abelian category has finite colimits, the evaluation functors preserve them, hence
preserve epimorphisms (Mathlib instance in `HomologicalComplexLimits`).
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_107405.main := by
  intro A ι _ _ c C D h
  constructor
  · intro _ i
    infer_instance
  · intro hf
    exact HomologicalComplex.epi_of_epi_f h hf
