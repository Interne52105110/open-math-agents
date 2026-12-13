import OMAStatements.S_mo_227488
import Mathlib

/-!
Differentiate each coordinate, using the fundamental theorem for the height.
The unit speed and angular length follow from the trigonometric identity.
-/

open OMA.S_mo_227488 in
theorem OMA.solution : type_of% @OMA.S_mo_227488.main := by
  intro r hr h1 t θ
  let f := fun s : ℝ => Real.sqrt (1 - r ^ 2 * Real.sin s ^ 2)
  have hc : Continuous f := by unfold f; fun_prop
  have hb : HasDerivAt (bProfile r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have ha := (Real.hasDerivAt_cos t).const_mul r
  have ht := (ha.mul_const (Real.cos θ)).prodMk ((ha.mul_const (Real.sin θ)).prodMk hb)
  have hu := ((Real.hasDerivAt_cos θ).const_mul (aProfile r t)).prodMk
    (((Real.hasDerivAt_sin θ).const_mul (aProfile r t)).prodMk (hasDerivAt_const θ (bProfile r t)))
  refine ⟨_, _, ht, hu, ?_, ?_, ?_⟩
  · have hs : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have hn : 0 ≤ 1 - r ^ 2 * Real.sin t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg r)]
    dsimp only [f]
    rw [Real.sq_sqrt hn]
    linear_combination r ^ 2 * Real.sin t ^ 2 * Real.sin_sq_add_cos_sq θ
  · dsimp only
    ring
  · dsimp only [aProfile]
    linear_combination r ^ 2 * Real.cos t ^ 2 * Real.sin_sq_add_cos_sq θ
