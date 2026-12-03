import OMAStatements.S_arxiv_2312_07985
import Mathlib

/-!
Substitute t ↦ τ t in each ray integral: the integrand picks up the factor (τ ^ k)⁻¹, the measure the
factor |τ⁻¹|, and the product of the direction components the factor τ ^ m.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_07985.main := by
  intro n m k f x ξ _ τ hτ
  simp only [OMA.S_arxiv_2312_07985.momentumRay]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hprod : ∏ j : Fin m, (τ • ξ) (i j) = τ ^ m * ∏ j : Fin m, ξ (i j) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hint : (∫ t : ℝ, t ^ k • f.coeff (x + t • τ • ξ) i) =
      ((τ ^ k)⁻¹ * |τ⁻¹|) • ∫ s : ℝ, s ^ k • f.coeff (x + s • ξ) i := by
    have h1 : ∀ t : ℝ, t ^ k • f.coeff (x + t • τ • ξ) i =
        (τ ^ k)⁻¹ • ((τ * t) ^ k • f.coeff (x + (τ * t) • ξ) i) := by
      intro t
      rw [show t • τ • ξ = (τ * t) • ξ by rw [smul_smul, mul_comm], smul_smul, mul_pow,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hτ), one_mul]
    simp only [h1]
    rw [MeasureTheory.integral_smul, MeasureTheory.Measure.integral_comp_mul_left
      (fun s : ℝ => s ^ k • f.coeff (x + s • ξ) i) τ, smul_smul]
  rw [hprod, hint, smul_smul, smul_smul]
  congr 1
  rw [zpow_sub₀ hτ, zpow_natCast, zpow_natCast, abs_inv]
  ring
