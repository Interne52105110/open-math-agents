import OMAStatements.S_arxiv_2010_01458
import Mathlib

/-!
Translation invariance of Lebesgue measure (valid without any integrability assumption) turns
the integral of the translates into the integral defining the Fourier transform, times the
plane wave `exp (ξ I)`; dividing by that nonzero integral gives the claim.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458.main := by
  intro σ a ξ ha hF
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hJ : 2 * (Real.pi : ℂ) * OMA.S_arxiv_2010_01458.activationFourier σ a =
      ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I) := by
    rw [OMA.S_arxiv_2010_01458.activationFourier, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  have hJne : (∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I)) ≠ 0 := by
    rw [← hJ]
    exact mul_ne_zero hpi hF
  have hshift : ∫ b : ℝ, σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * b * Complex.I) =
      (∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I)) *
        Complex.exp ((ξ : ℂ) * Complex.I) := by
    rw [← integral_mul_const (Complex.exp ((ξ : ℂ) * Complex.I))]
    have h := integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (f := fun t : ℝ => σ t * Complex.exp (-(a : ℂ) * t * Complex.I) *
        Complex.exp ((ξ : ℂ) * Complex.I)) (a⁻¹ * ξ)
    refine Eq.trans ?_ h
    congr 1
    funext b
    rw [mul_assoc (σ (a⁻¹ * ξ + b)), ← Complex.exp_add]
    congr 1
    congr 1
    have hinv : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha'
    push_cast
    linear_combination ((ξ : ℂ) * Complex.I) * hinv
  rw [hJ, hshift, ← mul_assoc, inv_mul_cancel₀ hJne, one_mul]
