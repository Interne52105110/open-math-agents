import OMAStatements.S_mo_499756
import Mathlib

/-!
Cancel each intermediate extension of scalars and compose the two equivalences.
-/

open TensorProduct.AlgebraTensorModule in
theorem OMA.solution : type_of% @OMA.S_mo_499756.main := by
  intro A B K L E _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨(cancelBaseChange A B L L E).trans (cancelBaseChange A K L L E).symm, ?_⟩
  intro l b x
  rw [LinearEquiv.trans_apply, cancelBaseChange_tmul, cancelBaseChange_symm_tmul,
    Algebra.smul_def, mul_comm (algebraMap B L b)]
