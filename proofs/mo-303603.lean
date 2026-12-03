import OMAStatements.S_mo_303603
import Mathlib

/-!
The product integral of `f z.1 - f z.2` equals `∫ f ∂μ - ∫ f ∂ν`, so the distance is the usual
supremum of `∫ f ∂μ - ∫ f ∂ν` over the unit ball of bounded continuous functions. Boundedness by 2,
symmetry (via `-f`), the triangle inequality and separation (via scaling and
`ext_of_forall_integral_eq_of_IsFiniteMeasure`) follow.
-/

open MeasureTheory in
open scoped BoundedContinuousFunction in
theorem OMA.solution : type_of% @OMA.S_mo_303603.main := by
  intro X _ _ _ _ μ ν σ _ _ _
  have key : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (f : X →ᵇ ℝ), ∫ z : X × X, f z.1 - f z.2 ∂μ₁.prod μ₂ = ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ := by
    intro μ₁ μ₂ _ _ f
    rw [integral_sub ((f.integrable μ₁).comp_fst μ₂) ((f.integrable μ₂).comp_snd μ₁),
      integral_fun_fst, integral_fun_snd]
    simp
  have hb : ∀ (μ₁ : Measure X) [IsProbabilityMeasure μ₁] (f : X →ᵇ ℝ), ‖f‖ ≤ 1 →
      |∫ x, f x ∂μ₁| ≤ 1 := by
    intro μ₁ _ f hf
    have := f.norm_integral_le_norm μ₁
    rw [Real.norm_eq_abs] at this
    linarith
  have hle : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (f : X →ᵇ ℝ), ‖f‖ ≤ 1 → ∫ z : X × X, f z.1 - f z.2 ∂μ₁.prod μ₂ ≤ 2 := by
    intro μ₁ μ₂ _ _ f hf
    rw [key]
    have h1 := hb μ₁ f hf
    have h2 := hb μ₂ f hf
    rw [abs_le] at h1 h2
    linarith
  have bdd : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      BddAbove {r | ∃ f : X →ᵇ ℝ, ‖f‖ ≤ 1 ∧ r = ∫ z : X × X, f z.1 - f z.2 ∂μ₁.prod μ₂} := by
    intro μ₁ μ₂ _ _
    refine ⟨2, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    exact hle μ₁ μ₂ f hf
  have ne : ∀ (μ₁ μ₂ : Measure X),
      {r | ∃ f : X →ᵇ ℝ, ‖f‖ ≤ 1 ∧ r = ∫ z : X × X, f z.1 - f z.2 ∂μ₁.prod μ₂}.Nonempty := by
    intro μ₁ μ₂
    exact ⟨0, 0, by simp, by simp⟩
  have mem : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (f : X →ᵇ ℝ), ‖f‖ ≤ 1 →
      ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ ≤ OMA.S_mo_303603.productDistance μ₁ μ₂ := by
    intro μ₁ μ₂ _ _ f hf
    exact le_csSup (bdd μ₁ μ₂) ⟨f, hf, (key μ₁ μ₂ f).symm⟩
  have le : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (c : ℝ),
      (∀ f : X →ᵇ ℝ, ‖f‖ ≤ 1 → ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ ≤ c) →
      OMA.S_mo_303603.productDistance μ₁ μ₂ ≤ c := by
    intro μ₁ μ₂ _ _ c h
    refine csSup_le (ne μ₁ μ₂) ?_
    rintro r ⟨f, hf, rfl⟩
    rw [key]
    exact h f hf
  have nonneg : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      0 ≤ OMA.S_mo_303603.productDistance μ₁ μ₂ := by
    intro μ₁ μ₂ _ _
    have := mem μ₁ μ₂ 0 (by simp)
    simpa using this
  have negm : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (f : X →ᵇ ℝ), ‖f‖ ≤ 1 →
      ∫ x, f x ∂μ₂ - ∫ x, f x ∂μ₁ ≤ OMA.S_mo_303603.productDistance μ₁ μ₂ := by
    intro μ₁ μ₂ _ _ f hf
    have := mem μ₁ μ₂ (-f) (by rwa [norm_neg])
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at this
    linarith
  have symm : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      OMA.S_mo_303603.productDistance μ₁ μ₂ ≤ OMA.S_mo_303603.productDistance μ₂ μ₁ := by
    intro μ₁ μ₂ _ _
    exact le μ₁ μ₂ _ (fun f hf => negm μ₂ μ₁ f hf)
  refine ⟨⟨nonneg μ ν, le μ ν 2 ?_⟩, ⟨?_, ?_⟩, le_antisymm (symm μ ν) (symm ν μ), ?_⟩
  · intro f hf
    have h1 := hb μ f hf
    have h2 := hb ν f hf
    rw [abs_le] at h1 h2
    linarith
  · intro h
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    have h1 : ∀ g : X →ᵇ ℝ, ‖g‖ ≤ 1 → ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
      intro g hg
      have a := mem μ ν g hg
      have b := negm μ ν g hg
      linarith
    intro f
    have hc : 0 < (‖f‖ + 1)⁻¹ := by positivity
    have hg : ‖(‖f‖ + 1)⁻¹ • f‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_le_one₀ (by positivity)]
      linarith
    have := h1 _ hg
    simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, integral_const_mul] at this
    exact mul_left_cancel₀ hc.ne' this
  · rintro rfl
    exact le_antisymm (le μ μ 0 (fun f _ => by simp)) (nonneg μ μ)
  · refine le μ σ _ (fun f hf => ?_)
    have a := mem μ ν f hf
    have b := mem ν σ f hf
    linarith
