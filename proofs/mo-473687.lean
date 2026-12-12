import OMAStatements.S_mo_473687
import Mathlib

/-!
Expand the coproduct by tensor induction to verify multiplication. For evaluation,
combine the two actions using the antipode identity before applying the functional.
-/

open OMA.S_mo_473687 in
theorem OMA.solution : type_of% @OMA.S_mo_473687.main := by
  intro k H _ _ _ M N _ _ _ _ _ _ _ _
  refine ⟨⟨?_, ?_⟩, ⟨by simp, by simp⟩, ⟨?_, ?_⟩, ?_⟩
  · apply TensorProduct.ext'
    intro m n
    simp [tensorAct, Algebra.TensorProduct.one_def, modRep]
  · intro a b
    unfold tensorAct
    rw [Bialgebra.comul_mul]
    generalize Coalgebra.comul (R := k) a = x
    generalize Coalgebra.comul (R := k) b = y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [add_mul, map_add, map_add, LinearMap.add_comp, hu, hv]
    | tmul u v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => rw [mul_add, map_add, map_add, LinearMap.comp_add, hp, hq]
      | tmul p q =>
        apply TensorProduct.ext'
        intro m n
        simp [Algebra.TensorProduct.tmul_mul_tmul, modRep, mul_smul]
  · ext f m
    simp [dualRep, modRep]
  · intro a b
    ext f m
    simp [dualRep, modRep, HopfAlgebra.antipode_mul_antidistrib, mul_smul]
  · intro h t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
    | tmul f m =>
      calc
        _ = f (LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H
              (Coalgebra.comul h)) • m) := by
          unfold tensorAct
          generalize Coalgebra.comul (R := k) h = x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv =>
            simp only [map_add, LinearMap.add_apply, add_smul, hu, hv]
          | tmul a b => simp [dualRep, modRep, evalMap, mul_smul]
        _ = _ := by
          rw [HopfAlgebra.mul_antipode_rTensor_comul_apply, algebraMap_smul]
          simp [evalMap]
