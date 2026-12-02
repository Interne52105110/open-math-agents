import OMAStatements.S_mo_283130
import Mathlib

/-!
All four facts are in Mathlib: the tensor product of maps on pure tensors, the exterior power of
a map on a wedge of vectors, the linear equivalence between linear maps and matrices once bases
are chosen, and the matrix of the transpose map in the dual bases.
-/

open scoped TensorProduct Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  refine ⟨?_, ?_⟩
  · intro K V W _ _ _ _ _ f n
    exact ⟨fun v v' => TensorProduct.map_tmul f f v v',
      fun vs => exteriorPower.map_apply_ιMulti f vs⟩
  · intro K V W _ _ _ _ _ m n b c
    refine ⟨fun A => ?_, fun f => LinearMap.toMatrix_transpose f⟩
    refine ⟨(LinearMap.toMatrix b c).symm A, (LinearMap.toMatrix b c).apply_symm_apply A, ?_⟩
    intro g hg
    rw [← hg, LinearEquiv.symm_apply_apply]
