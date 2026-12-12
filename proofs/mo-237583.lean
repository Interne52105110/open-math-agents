import OMAStatements.S_mo_237583
import Mathlib

/-!
Compare dimensions over the field. Over the algebra use distribution of base change.
-/

open TensorProduct.AlgebraTensorModule in
theorem OMA.solution : type_of% @OMA.S_mo_237583.main := by
  constructor
  · intro k _ A _ _ _ X Y _ _ _ _ _ _ ha hx hy
    constructor
    intro e
    have h := e.finrank_eq
    simp only [Module.finrank_tensorProduct] at h
    have hp := mul_pos (show 0 < Module.finrank k A by omega) (mul_pos hx hy)
    have ht := mul_lt_mul_of_pos_left (show 1 < Module.finrank k A by omega) hp
    nlinarith
  · intro k _ A _ _ X Y _ _ _ _
    exact ⟨distribBaseChange k A X Y, fun a x y => distribBaseChange_tmul k A x y a⟩
