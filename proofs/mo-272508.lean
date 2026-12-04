import OMAStatements.S_mo_272508
import Mathlib

/-!
Pointwise `‖B x (g x) (g x)‖ ≤ ‖B x‖ ‖g x‖²` by the operator norm bound for bilinear maps, and
the norm of an integral is at most the integral of a dominating integrable function. If
`‖B x‖ ≤ C` everywhere, monotonicity of the integral gives the second bound.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_272508.main := by
  intro N V _ μ T _ _ _ _ _ B g _ h2
  have hpt : ∀ x, ‖B x (g x) (g x)‖ ≤ ‖B x‖ * ‖g x‖ ^ 2 := by
    intro x
    have h := (B x).le_opNorm₂ (g x) (g x)
    rw [pow_two, ← mul_assoc]
    exact h
  have hmain : ‖∫ x, B x (g x) (g x) ∂μ‖ ≤ ∫ x, ‖B x‖ * ‖g x‖ ^ 2 ∂μ :=
    norm_integral_le_of_norm_le h2 (Filter.Eventually.of_forall hpt)
  refine ⟨hmain, fun C hC hg => hmain.trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono h2 (hg.const_mul C)
    (fun x => mul_le_mul_of_nonneg_right (hC x) (by positivity))
