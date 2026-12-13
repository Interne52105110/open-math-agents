import OMAStatements.S_mo_308699
import Mathlib

/-!
Use preservation of block triangularity under inversion with singleton blocks.
Each forbidden entry in the product vanishes term by term.
-/

open OMA.S_mo_308699 in
theorem OMA.solution : type_of% @OMA.S_mo_308699.main := by
  intro k _ n g h
  have hi : isUpperTri (↑g⁻¹ : Matrix (Fin n) (Fin n) k) := by
    let _ : Invertible (g.val) := g.isUnit.invertible
    rw [Matrix.coe_units_inv]
    intro i j hij
    have hb : Matrix.BlockTriangular g.val id := fun {_ _} e => h _ _ e
    exact Matrix.blockTriangular_inv_of_blockTriangular hb hij
  refine ⟨hi, ?_⟩
  intro X hx i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : j < a
  · rw [h a j ha, mul_zero]
  rw [Matrix.mul_apply]
  suffices (∑ b, (g⁻¹).val i b * X b a) = 0 by rw [this, zero_mul]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b < i
  · rw [hi i b hb, zero_mul]
  rw [hx b a (by omega), mul_zero]
