import OMAStatements.S_mo_63377
import Mathlib

/-!
Integrate by parts with a primitive vanishing at both endpoints. The discriminant
of the integral of a square gives the bound. A second primitive attains equality.
-/

open OMA.S_mo_63377 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_63377.main := by
  intro a b hab f hf hzero
  let F := antideriv a f
  have prim (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ) :
      HasDerivAt (antideriv a g) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => (prim f hf x).continuousAt
  have ha : F a = 0 := by simp [F, antideriv]
  have hb : F b = 0 := hzero
  have parts (p : ℝ → ℝ) (hp : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ p x)
      (hd : ContinuousOn (deriv p) (Set.Icc a b)) :
      (∫ x in a..b, f x * p x) = -(∫ x in a..b, F x * deriv p x) := by
    rw [← Set.uIcc_of_le hab] at hp hd
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := F) (u' := f) (v := p) (v' := deriv p)
      (fun x _ => prim f hf x) (fun x hx => (hp x hx).hasDerivAt)
      (hf.intervalIntegrable _ _) hd.intervalIntegrable
    rw [ha, hb] at h
    linarith
  refine ⟨ha, hb, ?_, ?_⟩
  · intro p hp _ hd
    refine ⟨parts p hp hd, ?_⟩
    rw [parts p hp hd, neg_sq]
    rw [← Set.uIcc_of_le hab] at hd
    have h (t : ℝ) : 0 ≤ (∫ x in a..b, F x ^ 2) * (t * t) +
        (2 * (∫ x in a..b, F x * deriv p x)) * t + (∫ x in a..b, deriv p x ^ 2) := by
      have i₁ : ContinuousOn (fun x => t^2 * F x^2) (Set.uIcc a b) :=
        continuousOn_const.mul (hF.continuousOn.pow 2)
      have i₂ : ContinuousOn (fun x => (2*t) * (F x * deriv p x)) (Set.uIcc a b) :=
        continuousOn_const.mul (hF.continuousOn.mul hd)
      have hi := intervalIntegral.integral_nonneg (μ := volume) hab
        (f := fun x => t^2 * F x^2 + (2*t) * (F x * deriv p x) + deriv p x^2)
        (fun x _ => by nlinarith [sq_nonneg (t * F x + deriv p x)])
      have i₃ : ContinuousOn (fun x => deriv p x ^ 2) (Set.uIcc a b) := hd.pow 2
      have i₄ : ContinuousOn (fun x => t^2 * F x^2 + (2*t) * (F x * deriv p x))
          (Set.uIcc a b) := i₁.add i₂
      rw [intervalIntegral.integral_add i₄.intervalIntegrable
        i₃.intervalIntegrable, intervalIntegral.integral_add i₁.intervalIntegrable
        i₂.intervalIntegrable, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hi
      linarith
    have d := discrim_le_zero h
    unfold discrim at d
    linarith
  · let p := antideriv a (fun x => -F x)
    have h (x : ℝ) : HasDerivAt p (-F x) x := prim _ hF.neg x
    have e : deriv p = fun x => -F x := funext fun x => (h x).deriv
    have hp := parts p (fun x _ => (h x).differentiableAt) (by rw [e]; exact hF.neg.continuousOn)
    refine ⟨p, h, ?_, ?_, ?_, ?_⟩
    · rw [(h a).deriv, ha, neg_zero]
    · rw [(h b).deriv, hb, neg_zero]
    · rw [hp, e]
      simp [mul_neg, intervalIntegral.integral_neg, sq, F]
    · rw [e]
      simp only [neg_sq, F]
