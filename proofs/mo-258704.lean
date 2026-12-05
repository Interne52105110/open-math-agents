import OMAStatements.S_mo_258704
import Mathlib

/-!
Fourier inversion writes `g z` as the integral of `exp (2 π i ⟪w, z⟫) • 𝓕 g w`. Hence
`g x - g y` is the integral of `(exp (2 π i ⟪w, x⟫) - exp (2 π i ⟪w, y⟫)) • 𝓕 g w`, whose norm is
at most `2 π ‖x - y‖ ‖w‖ ‖𝓕 g w‖`, giving `|f x - f y| ≤ 2 π ‖x - y‖ * moment g` for every
admissible `g`.
-/

open MeasureTheory in
open scoped FourierTransform SchwartzMap in
theorem OMA.solution : type_of% @OMA.S_mo_258704.main := by
  intro n B f hex x hx y hy hxy
  obtain ⟨g₀, hg₀⟩ := hex
  refine le_csInf ⟨_, g₀, hg₀, rfl⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  have hpos : 0 < 2 * Real.pi * ‖x - y‖ := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    positivity
  rw [div_le_iff₀ hpos]
  have hinv : ∀ z, g z = ∫ w, Complex.exp (↑(2 * Real.pi * inner ℝ w z) * Complex.I) • (𝓕 g) w := by
    intro z
    have h := congrFun (g.continuous.fourierInv_fourier_eq g.integrable (𝓕 g).integrable) z
    rw [Real.fourierInv_eq'] at h
    exact h.symm
  have hint : ∀ z, Integrable
      (fun w => Complex.exp (↑(2 * Real.pi * inner ℝ w z) * Complex.I) • (𝓕 g) w) := by
    intro z
    refine Integrable.mono' (𝓕 g).integrable.norm ?_ (ae_of_all _ fun w => ?_)
    · exact ((by fun_prop : Continuous fun w : OMA.S_mo_258704.E n =>
        Complex.exp (↑(2 * Real.pi * inner ℝ w z) * Complex.I)).smul
        (𝓕 g).continuous).aestronglyMeasurable
    · exact le_of_eq (by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have key : ((f x - f y : ℝ) : ℂ) = ∫ w, (Complex.exp (↑(2 * Real.pi * inner ℝ w x) * Complex.I)
      - Complex.exp (↑(2 * Real.pi * inner ℝ w y) * Complex.I)) • (𝓕 g) w := by
    simp_rw [sub_smul]
    rw [integral_sub (hint x) (hint y), ← hinv x, ← hinv y, hg.2 x hx, hg.2 y hy,
      Complex.ofReal_sub]
  have hexp : ∀ a b : ℝ, ‖Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)‖
      ≤ |a - b| := by
    intro a b
    have e : Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)
        = Complex.exp (↑b * Complex.I) * (Complex.exp (Complex.I * ↑(a - b)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hb : ∀ w, ‖(Complex.exp (↑(2 * Real.pi * inner ℝ w x) * Complex.I)
      - Complex.exp (↑(2 * Real.pi * inner ℝ w y) * Complex.I)) • (𝓕 g) w‖
      ≤ (2 * Real.pi * ‖x - y‖) * (‖w‖ * ‖(𝓕 g) w‖) := by
    intro w
    rw [norm_smul, ← mul_assoc]
    gcongr
    refine (hexp _ _).trans ?_
    calc |2 * Real.pi * inner ℝ w x - 2 * Real.pi * inner ℝ w y|
        = 2 * Real.pi * |inner ℝ w (x - y)| := by
          rw [← mul_sub, inner_sub_right, abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ 2 * Real.pi * (‖w‖ * ‖x - y‖) := by
          gcongr
          exact abs_real_inner_le_norm w (x - y)
      _ = 2 * Real.pi * ‖x - y‖ * ‖w‖ := by ring
  have hm : Integrable (fun w => ‖w‖ * ‖(𝓕 g) w‖) := by
    have h := (𝓕 g).integrable_pow_mul volume 1
    simp only [pow_one] at h
    exact h
  calc |f x - f y| = ‖((f x - f y : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∫ w, (Complex.exp (↑(2 * Real.pi * inner ℝ w x) * Complex.I)
      - Complex.exp (↑(2 * Real.pi * inner ℝ w y) * Complex.I)) • (𝓕 g) w‖ := by rw [key]
    _ ≤ ∫ w, (2 * Real.pi * ‖x - y‖) * (‖w‖ * ‖(𝓕 g) w‖) :=
        norm_integral_le_of_norm_le (hm.const_mul _) (ae_of_all _ hb)
    _ = OMA.S_mo_258704.moment g * (2 * Real.pi * ‖x - y‖) := by
        unfold OMA.S_mo_258704.moment
        rw [integral_const_mul, mul_comm]
