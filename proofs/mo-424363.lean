import OMAStatements.S_mo_424363
import Mathlib

/-!
Translate the integral so the Gaussian is centered. Integration by parts gives
the moment recurrence. Multiplication by successive powers of twice the
imaginary unit converts it to the physicists' Hermite recurrence.
-/

open OMA.S_mo_424363 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_424363.main := by
  intro n b
  let g := fun x : ℝ => Real.exp (-(x ^ 2))
  let f := fun (m : ℕ) (x : ℝ) => (x + b) ^ m * g x
  let M := fun m => ∫ x : ℝ, f m x
  have hi (m k : ℕ) : Integrable (fun x : ℝ => x ^ k * f m x) := by
    induction m generalizing k with
    | zero =>
      simpa [f, g] using integrable_rpow_mul_exp_neg_mul_sq
        (by norm_num : (0 : ℝ) < 1) (show (-1 : ℝ) < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])
    | succ m ih =>
      refine ((ih (k + 1)).add ((ih k).const_mul b)).congr (Filter.Eventually.of_forall ?_)
      intro x
      change x ^ (k + 1) * f m x + b * (x ^ k * f m x) = x ^ k * f (m + 1) x
      simp only [f, pow_succ]
      ring
  have hf (m : ℕ) : Integrable (f m) := by simpa using hi m 0
  have recM (m : ℕ) : M (m + 1) = b * M m + (m : ℝ) / 2 * M (m - 1) := by
    let u := fun x : ℝ => (x + b) ^ m
    let du := fun x : ℝ => (m : ℝ) * (x + b) ^ (m - 1)
    let dg := fun x : ℝ => -2 * x * g x
    have hu (x : ℝ) : HasDerivAt u (du x) x := by
      simpa [u, du] using (((hasDerivAt_id' x).add_const b).fun_pow m)
    have hg (x : ℝ) : HasDerivAt g (dg x) x := by
      convert (((hasDerivAt_id' x).pow 2).neg.exp) using 1
      · simp [g]
      · simp [dg, g]
        ring
    have e₁ : u * dg = fun x => -2 * (f (m+1) x - b * f m x) := by
      ext x
      simp only [Pi.mul_apply, u, dg, f, pow_succ]
      ring
    have e₂ : du * g = fun x => (m : ℝ) * f (m-1) x := by
      ext x
      simp only [Pi.mul_apply, du, f, mul_assoc]
    have hsub := (hf (m+1)).sub ((hf m).const_mul b)
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := u) (v := g) (u' := du) (v' := dg)
      (fun x _ => hu x) (fun x _ => hg x)
      (by rw [e₁]; exact hsub.const_mul _) (by rw [e₂]; exact (hf _).const_mul _) (hf m)
    change (∫ x, (u * dg) x) = - ∫ x, (du * g) x at h
    rw [e₁, e₂, integral_const_mul, integral_sub (hf _) ((hf m).const_mul b),
      integral_const_mul, integral_const_mul] at h
    unfold M
    linarith
  have h0 : M 0 = Real.sqrt Real.pi := by
    simpa [M, f, g] using integral_gaussian 1
  let c : ℂ := 2 * Complex.I
  have hM (m : ℕ) : c ^ m * (M m : ℂ) =
      (Real.sqrt Real.pi : ℂ) * physHermite m (Complex.I * b) := by
    induction m using Nat.twoStepInduction with
    | zero => simp [h0, physHermite]
    | one =>
      rw [recM 0, physHermite, h0]
      simp [c]
      ring
    | more m hm hs =>
      rw [recM (m+1), Nat.add_sub_cancel, physHermite]
      push_cast
      rw [mul_sub, mul_left_comm (↑(Real.sqrt Real.pi) : ℂ), ← hs,
        mul_left_comm (↑(Real.sqrt Real.pi) : ℂ), ← hm]
      have hc : c ^ 2 = -4 := by
        unfold c
        rw [mul_pow, Complex.I_sq]
        norm_num
      rw [← mul_assoc (2 : ℂ) Complex.I, show 2 * Complex.I = c from rfl, pow_add, pow_succ c m]
      linear_combination ((m : ℂ) + 1) / 2 * c ^ m * (M m : ℂ) * hc
  rw [← integral_add_right_eq_self (fun x : ℝ =>
    (x : ℂ) ^ n * Complex.exp (-((x - b : ℂ) ^ 2))) b]
  simp only [Complex.ofReal_add, add_sub_cancel_right]
  change _ = c ^ (-(n : ℤ)) * _ * _
  rw [mul_assoc, ← hM, zpow_neg, zpow_natCast, inv_mul_cancel_left₀
    (pow_ne_zero n (show c ≠ 0 by simp [c]))]
  unfold M
  rw [← integral_complex_ofReal]
  simp [f, g, Complex.ofReal_exp]
