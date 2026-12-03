import OMAStatements.S_mo_212117
import Mathlib

/-!
Product rule for `X * (Ring.inverse ∘ Y)` together with the derivative of `Ring.inverse` at a unit
`u = Y t`, which is `h ↦ -u⁻¹ h u⁻¹`. With `Y' = B Y` this gives `-u⁻¹ B`, hence the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY ⟨u, hu⟩
  have h1 : HasFDerivAt (𝕜 := ℝ) Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (↑u⁻¹ : R) (↑u⁻¹ : R)) (Y t) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have h2 := hX.mul (h1.comp_hasDerivAt t hY)
  have hi : Ring.inverse (Y t) = ↑u⁻¹ := by
    rw [← hu]
    exact Ring.inverse_unit u
  refine HasDerivAt.congr_deriv h2 ?_
  symm
  simp only [Function.comp_apply, hi, neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  rw [← hu]
  have hm : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
  calc A t * (X t * ↑u⁻¹) - X t * ↑u⁻¹ * B t
      = A t * X t * ↑u⁻¹ + X t * -(↑u⁻¹ * B t * ((u : R) * ↑u⁻¹)) := by
        rw [hm]; noncomm_ring
    _ = A t * X t * ↑u⁻¹ + X t * -(↑u⁻¹ * (B t * ↑u) * ↑u⁻¹) := by noncomm_ring
