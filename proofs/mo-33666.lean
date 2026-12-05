import OMAStatements.S_mo_33666
import Mathlib

/-!
The multiplicity is the scalar product of the characters of `U` and `V ⊗ W`
(`FDRep.scalar_product_char_eq_finrank_equivariant`), and the character of a tensor
product is the product of the characters (`FDRep.char_tensor`).
-/

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_33666.main := by
  intro K _ _ _ n U V W _ _ _
  have : Invertible (Nat.card (Matrix.GeneralLinearGroup (Fin n) K) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← FDRep.scalar_product_char_eq_finrank_equivariant U (V ⊗ W), FDRep.char_tensor,
    Fintype.card_eq_nat_card]
  simp only [Pi.mul_apply]
