import OMAStatements.S_mo_266521
import Mathlib

/-!
Left and right multiplication by a are bijections (inverses given by multiplication by the
inverse of a). Taking inversion as the row, column and symbol permutation, the identity
(a * b)⁻¹ = b⁻¹ * a⁻¹ gives the isotopy to the transpose.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G _
  refine ⟨fun a => ⟨⟨fun b c h => mul_left_cancel h, fun b => ⟨a⁻¹ * b, mul_inv_cancel_left a b⟩⟩,
    ⟨fun b c h => mul_right_cancel h, fun b => ⟨b * a⁻¹, inv_mul_cancel_right b a⟩⟩⟩,
    Equiv.inv G, Equiv.inv G, Equiv.inv G, fun a b => ?_⟩
  exact mul_inv_rev a b
