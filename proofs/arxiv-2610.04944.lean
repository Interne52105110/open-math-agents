import OMAStatements.S_arxiv_2610_04944
import Mathlib

/-!
The integrand f u = u ^ 2 (u - 1) / (1 + u ^ 2) is continuous, so by the fundamental theorem
of calculus the potential has derivative 120 f. Differentiating the quotient gives the second
derivative, whose size is bounded since the numerator 1 - t ^ 2 + 2 t is at most 2 (1 + t ^ 2) ^ 2
in absolute value. The integrand has the sign of u - 1, which gives nonnegativity, and on [0, 1]
it is at least u ^ 3 - u ^ 2, whose integral is -1/12, so the potential at 0 is at most 10.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  have hcont : Continuous fun u : ℝ => u ^ 2 * (u - 1) / (1 + u ^ 2) :=
    (by fun_prop : Continuous fun u : ℝ => u ^ 2 * (u - 1)).div (by fun_prop)
      (fun u => by positivity)
  have hD : ∀ t : ℝ, HasDerivAt OMA.S_arxiv_2610_04944.potential
      (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 1 t)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_mul 120
  have hderiv : deriv OMA.S_arxiv_2610_04944.potential =
      fun t : ℝ => 120 * (t ^ 2 * (t - 1) / (1 + t ^ 2)) := funext fun t => (hD t).deriv
  have h2 : ∀ t : ℝ, HasDerivAt (deriv OMA.S_arxiv_2610_04944.potential)
      (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
    intro t
    rw [hderiv]
    have hne : (1 + t ^ 2) ≠ 0 := by positivity
    have ha : HasDerivAt (fun x : ℝ => x ^ 2 * (x - 1)) (3 * t ^ 2 - 2 * t) t :=
      ((hasDerivAt_pow 2 t).mul ((hasDerivAt_id' t).sub_const 1)).congr_deriv (by
        rw [show (2 : ℕ) - 1 = 1 from rfl]
        push_cast
        ring)
    have hb : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by
        rw [show (2 : ℕ) - 1 = 1 from rfl]
        push_cast
        ring)
    have hq : HasDerivAt (fun x : ℝ => 120 * (x ^ 2 * (x - 1) / (1 + x ^ 2)))
        (120 * (((3 * t ^ 2 - 2 * t) * (1 + t ^ 2) - t ^ 2 * (t - 1) * (2 * t)) /
          (1 + t ^ 2) ^ 2)) t := (ha.div hb hne).const_mul 120
    refine hq.congr_deriv ?_
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, fun t => ⟨?_, hD t, h2 t, ?_⟩⟩
  · simp [OMA.S_arxiv_2610_04944.potential]
  · have hle : ∫ u in (0 : ℝ)..1, (u ^ 3 - u ^ 2) ≤
        ∫ u in (0 : ℝ)..1, u ^ 2 * (u - 1) / (1 + u ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous fun u : ℝ => u ^ 3 - u ^ 2).intervalIntegrable 0 1)
        (hcont.intervalIntegrable 0 1)
      intro u hu
      have h0 := hu.1
      have h1 := hu.2
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (pow_nonneg h0 4) (sub_nonneg.2 h1)]
    have hval : ∫ u in (0 : ℝ)..1, (u ^ 3 - u ^ 2) = -1 / 12 := by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun u : ℝ => u ^ 3).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun u : ℝ => u ^ 2).intervalIntegrable 0 1),
        integral_pow, integral_pow]
      norm_num
    simp only [OMA.S_arxiv_2610_04944.potential]
    rw [intervalIntegral.integral_symm]
    linarith
  · rw [hderiv]
    simp
  · rw [hderiv]
    simp
  · simp only [OMA.S_arxiv_2610_04944.potential]
    apply mul_nonneg (by norm_num)
    rcases le_total 1 t with h | h
    · apply intervalIntegral.integral_nonneg h
      intro u hu
      have h1 := hu.1
      apply div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (by positivity)
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg h
      intro u hu
      have h1 := hu.2
      rw [← neg_div]
      apply div_nonneg (by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2 h1)])
        (by positivity)
  · rw [(h2 t).deriv]
    have hpos : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have hup : (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg (t - 1), sq_nonneg t, sq_nonneg (t ^ 2)]
    have hlo : -2 ≤ (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 := by
      rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg (t + 1), sq_nonneg t, sq_nonneg (t ^ 2)]
    rw [abs_le]
    constructor <;> nlinarith
