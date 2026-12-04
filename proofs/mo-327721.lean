import OMAStatements.S_mo_327721
import Mathlib

/-!
The first parts are direct computations. For the holonomy part, the solution of
z' = c (z^2 + 1) through chart u is Z u t = chart (u * exp (-4 pi t)), with
W u t = exp (c t) and multiplier k = exp (-4 pi); chart is injective on the disc.
-/

open OMA.S_mo_327721 in
theorem OMA.solution : type_of% @OMA.S_mo_327721.main := by
  intro V L c
  have hchart : ∀ w : ℂ, 1 - w ≠ 0 →
      HasDerivAt chart (Complex.I * ((1 * (1 - w) - (1 + w) * (-1)) / (1 - w) ^ 2)) w := by
    intro w hw
    have h1 : HasDerivAt (fun u : ℂ => 1 + u) 1 w := (hasDerivAt_id w).const_add 1
    have h2 : HasDerivAt (fun u : ℂ => 1 - u) (-1) w := (hasDerivAt_id w).const_sub 1
    exact (h1.div h2 hw).const_mul Complex.I
  have hone : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ≠ 0 := by
    intro w hw h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hw
    exact lt_irrefl _ hw
  have hinj : ∀ a b : ℂ, 1 - a ≠ 0 → 1 - b ≠ 0 → chart a = chart b → a = b := by
    intro a b ha hb h
    unfold chart at h
    have h' : (1 + a) / (1 - a) = (1 + b) / (1 - b) := mul_left_cancel₀ Complex.I_ne_zero h
    rw [div_eq_div_iff ha hb] at h'
    linear_combination h' / 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((Complex.I ^ 2 + 1 : ℂ), (0 : ℂ)) = 0
    rw [Complex.I_sq]
    simp
  · ext p
    constructor
    · rintro ⟨s, rfl⟩
      show Complex.I = Complex.I ∧ Complex.exp s ≠ 0
      exact ⟨rfl, Complex.exp_ne_zero s⟩
    · intro hp
      obtain ⟨h1, h2⟩ := (hp : p.1 = Complex.I ∧ p.2 ≠ 0)
      exact ⟨Complex.log p.2, Prod.ext h1.symm (Complex.exp_log h2)⟩
  · intro s
    constructor
    · have h0 : (V (Complex.I, Complex.exp s)).1 = 0 := by
        show Complex.I ^ 2 + 1 = 0
        rw [Complex.I_sq]
        ring
      rw [h0]
      exact hasDerivAt_const s Complex.I
    · exact Complex.hasDerivAt_exp s
  · intro p hp
    obtain ⟨h1, h2⟩ := (hp : p.1 = Complex.I ∧ p.2 ≠ 0)
    refine ⟨fun h => h2 (congrArg Prod.snd h), fun h => ?_⟩
    have h3 := h.1
    rw [h1, Complex.I_im] at h3
    exact one_ne_zero h3
  · simp [chart]
  · rw [show (2 * Complex.I) = Complex.I * ((1 * (1 - 0) - (1 + 0) * (-1)) / (1 - 0) ^ 2) by ring]
    exact hchart 0 (by norm_num)
  · obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, r < 0 ∧ (r : ℂ) = -(4 * (Real.pi : ℂ)) :=
      ⟨-(4 * Real.pi), by linarith [Real.pi_pos], by norm_num⟩
    have hk : ‖Complex.exp (r : ℂ)‖ < 1 := by
      rw [Complex.norm_exp_ofReal, Real.exp_lt_one_iff]
      exact hr
    refine ⟨fun u τ => chart (u * Complex.exp (r * τ)), fun _ τ => Complex.exp (c * τ),
      Complex.exp r, hk, Complex.exp_ne_zero _, ?_⟩
    intro u hu
    have hw : ∀ t : ℝ, 0 ≤ t → ‖u * Complex.exp (r * t)‖ < 1 := by
      intro t ht
      rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal]
      have h1 : Real.exp (r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ‖u‖ * Real.exp (r * t) ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg u)
        _ < 1 := by rw [mul_one]; exact hu
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · show chart (u * Complex.exp (r * 1)) = chart (Complex.exp r * u)
      rw [mul_one, mul_comm]
    · show Complex.exp (c * 1) = 1
      rw [mul_one]
      exact Complex.exp_two_pi_mul_I
    · intro hu0 h
      have h' : chart (u * Complex.exp r) = chart u := by simpa using h
      have hu' : ‖u * Complex.exp r‖ < 1 := by
        rw [norm_mul]
        calc ‖u‖ * ‖Complex.exp r‖ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hk.le (norm_nonneg u)
          _ < 1 := by rw [mul_one]; exact hu
      have e := hinj _ _ (hone _ hu') (hone _ hu) h'
      have e1 : Complex.exp r = 1 := mul_left_cancel₀ hu0 (by rw [mul_one]; exact e)
      rw [e1, norm_one] at hk
      exact lt_irrefl _ hk
    · intro t ht
      have hwt := hw t ht.1
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rintro rfl
        simp [chart]
      · have hinner : HasDerivAt (fun τ : ℂ => u * Complex.exp (r * τ))
            (u * (Complex.exp (r * t) * (r * 1))) (t : ℂ) :=
          (((hasDerivAt_id (t : ℂ)).const_mul (r : ℂ)).cexp).const_mul u
        have hcomp := (hchart _ (hone _ hwt)).comp (t : ℂ) hinner
        have hA : (1 - u * Complex.exp (r * t)) ^ 2 * ((1 - u * Complex.exp (r * t)) ^ 2)⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero 2 (hone _ hwt))
        have hval : Complex.I * ((1 * (1 - u * Complex.exp (r * t))
              - (1 + u * Complex.exp (r * t)) * (-1)) / (1 - u * Complex.exp (r * t)) ^ 2)
              * (u * (Complex.exp (r * t) * (r * 1)))
            = 2 * Real.pi * Complex.I * ((Complex.I * ((1 + u * Complex.exp (r * t))
              / (1 - u * Complex.exp (r * t)))) ^ 2 + 1) := by
          rw [mul_pow, div_pow]
          linear_combination
            (2 * Complex.I * ((1 - u * Complex.exp (r * t)) ^ 2)⁻¹ * (u * Complex.exp (r * t))) * hr'
            - (2 * Real.pi * Complex.I * (1 + u * Complex.exp (r * t)) ^ 2
                * ((1 - u * Complex.exp (r * t)) ^ 2)⁻¹) * Complex.I_sq
            + (2 * Real.pi * Complex.I) * hA
        exact hcomp.congr_deriv hval
      · have h : HasDerivAt (fun τ : ℂ => Complex.exp (c * τ)) (Complex.exp (c * t) * (c * 1)) (t : ℂ) :=
          ((hasDerivAt_id (t : ℂ)).const_mul c).cexp
        have e : Complex.exp (c * t) * (c * 1) = c * Complex.exp (c * t) := by ring
        exact h.congr_deriv e
