import OMAStatements.S_arxiv_2305_03654
import Mathlib

/-!
Both identities follow from the fundamental theorem of calculus on [-R, 0].
For the first, c * u - u₁ has derivative c * u₁ - u₂ = v ^ α.
For the second, -(u₁ * exp (-c (s + R))) has derivative (c u₁ - u₂) exp (...) = v ^ α exp (...).
The boundary values then give c and c θ.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_03654.main := by
  intro R c θ α hR _hc _hθ hα u u₁ u₂ v hu hu₁ hv hdu hdu₁ hode h1 h2 h3 h4
  have hle : -R ≤ (0 : ℝ) := by linarith
  have hvα : ContinuousOn (fun s => v s ^ α) (Set.Icc (-R) 0) :=
    (Real.continuous_rpow_const hα.1.le).comp_continuousOn hv
  have hE : Continuous (fun s : ℝ => Real.exp (-c * (s + R))) := by fun_prop
  have e1 : (∫ s in (-R)..0, v s ^ α) = (c * u 0 - u₁ 0) - (c * u (-R) - u₁ (-R)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => c * u s - u₁ s)
      (f' := fun s => v s ^ α) hle ((continuousOn_const.mul hu).sub hu₁)
      (fun s hs => (((hdu s hs).const_mul c).sub (hdu₁ s hs)).congr_deriv
        (by linarith [hode s hs]))
      (hvα.intervalIntegrable_of_Icc hle)
  have e2 : (∫ s in (-R)..0, v s ^ α * Real.exp (-c * (s + R))) =
      -(u₁ 0 * Real.exp (-c * (0 + R))) - -(u₁ (-R) * Real.exp (-c * (-R + R))) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun s => -(u₁ s * Real.exp (-c * (s + R))))
      (f' := fun s => v s ^ α * Real.exp (-c * (s + R))) hle
      ((hu₁.mul hE.continuousOn).neg)
      (fun s hs => (((hdu₁ s hs).mul
        (((hasDerivAt_id' s).add_const R).const_mul (-c)).exp).neg).congr_deriv
        (by linear_combination (-Real.exp (-c * (s + R))) * hode s hs))
      ((hvα.mul hE.continuousOn).intervalIntegrable_of_Icc hle)
  refine ⟨?_, ?_⟩
  · rw [e1, h1, h2, h3, h4]
    ring
  · rw [e2, h4, h2, neg_add_cancel, mul_zero, Real.exp_zero]
    ring
