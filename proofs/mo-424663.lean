import OMAStatements.S_mo_424663
import Mathlib

/-!
The integral has increasing derivative ψ, giving convexity.
Compare the integrand with zero and with its right endpoint value.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424663.main := by
  intro ψ hc hm hz Ψ
  have hd (x : ℝ) : HasDerivAt Ψ (ψ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hf : Differentiable ℝ Ψ := fun x => (hd x).differentiableAt
  have hn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ψ x := hz ▸ hm hx
  refine ⟨fun t ht => intervalIntegral.integral_nonneg ht (fun x hx => hn x hx.1),
    ?_, ?_, ?_⟩
  · intro x hx y _ hxy
    change (∫ s in (0 : ℝ)..x, ψ s) ≤ ∫ s in (0 : ℝ)..y, ψ s
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
      (hc.intervalIntegrable x y)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy
      (fun z hz' => hn z (le_trans hx hz'.1)))
  · apply MonotoneOn.convexOn_of_deriv (convex_Ici _) hf.continuous.continuousOn
      hf.differentiableOn
    rw [show deriv Ψ = ψ from funext fun x => (hd x).deriv]
    exact hm.monotoneOn _
  · intro t ht
    calc
      Ψ t ≤ ∫ _s in (0 : ℝ)..t, ψ t :=
        intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t)
          (continuous_const.intervalIntegrable 0 t) (fun _ hx => hm hx.2)
      _ = t * ψ t := by simp
