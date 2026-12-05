import OMAStatements.S_mo_118316
import Mathlib

/-!
The statement is false for `n = 1`, `j = 0`, `p = ∞`, `q = 1`. Take `ξ₀` of norm `1` (inside the
annulus) and the character `f x = 𝐞 ⟪x, ξ₀⟫`. It is bounded, so it lies in `L^∞`. For a Schwartz
function `φ` whose support misses the annulus, `∫ f · 𝓕 φ = 𝓕⁻ (𝓕 φ) ξ₀ = φ ξ₀ = 0` by Fourier
inversion. But `‖f x‖ = 1` everywhere, so `‖f‖₁ = volume univ = ∞`, while `C ‖f‖_∞ < ∞`.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118316.main) := by
  intro h
  obtain ⟨C, -, H⟩ := h 1 0 ⊤ 1 one_pos le_top le_rfl
  obtain ⟨ξ0, hξ0n⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 1)) zero_le_one
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 1) =>
      ((Real.fourierChar (inner ℝ x ξ0) : Circle) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin 1) =>
      ((Real.fourierChar (inner ℝ x ξ0) : Circle) : ℂ)) ⊤ volume :=
    memLp_top_of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (Circle.norm_coe _).le)
  have hle := H _ hmem (by
    intro φ _ hφ
    have hS : ξ0 ∈ {ξ : EuclideanSpace ℝ (Fin 1) |
        (2 : ℝ) ^ ((0 : ℤ) - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ ((0 : ℤ) + 1)} := by
      show (2 : ℝ) ^ ((0 : ℤ) - 1) ≤ ‖ξ0‖ ∧ ‖ξ0‖ ≤ (2 : ℝ) ^ ((0 : ℤ) + 1)
      rw [hξ0n]
      norm_num
    have hξ : ξ0 ∉ tsupport (φ : _ → ℂ) := Set.disjoint_right.mp hφ hS
    have hinv := Continuous.fourierInv_fourier_eq φ.continuous φ.integrable
      (by rw [← SchwartzMap.fourier_coe]; exact (FourierTransform.fourier φ).integrable)
    have h0 := congrFun hinv ξ0
    rw [Real.fourierInv_eq, image_eq_zero_of_notMem_tsupport hξ] at h0
    simp only [Circle.smul_def, smul_eq_mul] at h0
    exact h0)
  have hn : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖((Real.fourierChar (inner ℝ x ξ0) : Circle) : ℂ)‖ₑ = 1 := fun x => by
    rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one]
  have h1 : eLpNorm (fun x : EuclideanSpace ℝ (Fin 1) =>
      ((Real.fourierChar (inner ℝ x ξ0) : Circle) : ℂ)) 1 volume = ⊤ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp only [hn, lintegral_const, one_mul]
    exact measure_univ_of_isAddLeftInvariant volume
  rw [h1] at hle
  exact absurd hle (not_le.mpr (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem.eLpNorm_lt_top))
