import OMAStatements.S_mo_76171
import Mathlib

/-!
For almost every outcome the box is nondegenerate in the weak sense `a ≤ b`, the field is
differentiable and its divergence is integrable on the box, so the divergence theorem on a box
applies and the flux equals the integrated divergence. The moments then agree because the two
integrands agree almost surely.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76171.main := by
  intro Ω _ μ _ n a b F _ _ _ h
  have key : ∀ᵐ ω ∂μ, OMA.S_mo_76171.flux (a ω) (b ω) (F ω) =
      OMA.S_mo_76171.divVolume (a ω) (b ω) (F ω) := by
    filter_upwards [h] with ω hω
    obtain ⟨hle, hd, hi⟩ := hω
    exact (MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable (a ω) (b ω) hle (F ω)
      (fderiv ℝ (F ω)) ∅ Set.countable_empty hd.continuous.continuousOn
      (fun x _ => (hd x).hasFDerivAt) hi).symm
  refine ⟨key, fun p _ => MeasureTheory.integral_congr_ae ?_⟩
  filter_upwards [key] with ω hω
  exact congrArg (fun y => y ^ p) hω
