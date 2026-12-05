import OMAStatements.S_mo_89047
import Mathlib

/-!
Write `a` and `b` for the means of `X` and `Y`. Expanding the product gives
`(X - a) (Y - b) = (X Y - b X) - (a Y - a b)`; by linearity of the integral and since the
measure has total mass one, its integral is `E[XY] - a b`, which is the identity.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  have h1 : ∫ ω, (X ω - ∫ z, X z ∂μ) * (Y ω - ∫ z, Y z ∂μ) ∂μ =
      ∫ ω, ((X ω * Y ω - (∫ z, Y z ∂μ) * X ω) -
        ((∫ z, X z ∂μ) * Y ω - (∫ z, X z ∂μ) * (∫ z, Y z ∂μ))) ∂μ := by
    congr 1
    ext ω
    ring
  have i1 : Integrable (fun ω => X ω * Y ω - (∫ z, Y z ∂μ) * X ω) μ :=
    hXY.sub (hX.const_mul _)
  have i2 : Integrable (fun ω => (∫ z, X z ∂μ) * Y ω - (∫ z, X z ∂μ) * (∫ z, Y z ∂μ)) μ :=
    (hY.const_mul _).sub (integrable_const _)
  rw [h1, integral_sub i1 i2,
    integral_sub hXY (hX.const_mul _), integral_sub (hY.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring
