import OMAStatements.S_mo_336468
import Mathlib

/-!
Invariance of the j-invariant under an admissible change of variables is the Mathlib lemma
`WeierstrassCurve.variableChange_j`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336468.main :=
  fun _ _ W _ C => WeierstrassCurve.variableChange_j W C
