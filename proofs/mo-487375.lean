import OMAStatements.S_mo_487375
import Mathlib

/-!
Use naturality of reindexing. The constant family of maps
is unchanged by precomposition with the inverse permutation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487375.main := by
  intro K V _ _ _ r g σ x
  exact PiTensorProduct.map_reindex (fun _ : Fin r => g.toLinearMap) σ x
