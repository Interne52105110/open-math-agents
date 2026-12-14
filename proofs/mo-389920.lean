import OMAStatements.S_mo_389920
import Mathlib

/-!
Divide a solution by the exponential wave. The quotient has zero derivative,
so the boundary condition determines the exponential at time one.
-/

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_389920.main := by
  let w (a t : ℝ) := exp ((t : ℂ) * (a * I))
  have dw (a t : ℝ) : HasDerivAt (w a) (w a t * (a * I)) t := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (t : ℂ)).mul_const ((a : ℂ) * I)).cexp.comp_ofReal)
  have hw (a : ℝ) : Differentiable ℝ (w a) := fun t => (dw a t).differentiableAt
  have eqw (a t : ℝ) : -I * deriv (w a) t = (a : ℂ) * w a t := by
    rw [(dw a t).deriv]
    linear_combination -(a : ℂ) * w a t * I_sq
  have nz (a t : ℝ) : w a t ≠ 0 := exp_ne_zero _
  have crit (a : ℝ) (b : ℂ) :
      (∃ u : ℝ → ℂ, Differentiable ℝ u ∧
        (∀ t, -I * deriv u t = (a : ℂ) * u t) ∧
        u 1 = b * u 0 ∧ ∃ t, u t ≠ 0) ↔ exp (a * I) = b := by
    constructor
    · rintro ⟨u, hu, he, hb, t, ht⟩
      have hd (x : ℝ) : HasDerivAt (fun y => u y / w a y) 0 x := by
        have h := (hu x).hasDerivAt.div (dw a x) (nz a x)
        have h0 : deriv u x * w a x - u x * (w a x * (a * I)) = 0 := by
          linear_combination I * w a x * he x + deriv u x * w a x * I_sq
        rw [h0, zero_div] at h
        exact h
      have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
        (fun x => (hd x).deriv)
      have hzero : u 0 ≠ 0 := by
        intro h
        have hh := hc t 0
        change u t / w a t = u 0 / w a 0 at hh
        rw [h, zero_div] at hh
        exact div_ne_zero ht (nz a t) hh
      have hh := hc 1 0
      change u 1 / w a 1 = u 0 / w a 0 at hh
      simp [w, hb] at hh
      exact mul_right_cancel₀ hzero (by
        rw [div_eq_iff (exp_ne_zero _)] at hh
        linear_combination -hh)
    · intro h
      exact ⟨w a, hw a, eqw a, by simp [w, h], 0, nz a 0⟩
  have per (a : ℝ) : exp (a * I) = 1 ↔ ∃ n : ℤ, a = 2 * Real.pi * n := by
    rw [Complex.exp_eq_one_iff]
    apply exists_congr
    intro n
    constructor
    · intro h
      have hi := congrArg Complex.im h
      simp at hi
      linarith
    · intro h
      rw [h]
      push_cast
      ring
  refine ⟨fun a => ?_, fun a => ?_, fun a => ⟨w a, hw a, eqw a, ?_⟩⟩
  · simpa only [one_mul] using (crit a 1).trans (per a)
  · have hh := per (a - Real.pi)
    rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg_eq_neg_div, div_one,
      neg_eq_iff_eq_neg] at hh
    have h := crit a (-1)
    simp only [neg_one_mul] at h
    refine h.trans (hh.trans ?_)
    apply exists_congr
    intro n
    constructor <;> intro h <;> linarith
  · intro t
    rw [show w a t = exp (↑(t * a) * I) by simp [w, mul_assoc]]
    exact norm_exp_ofReal_mul_I _
