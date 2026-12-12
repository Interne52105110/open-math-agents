import OMAStatements.S_mo_435049
import Mathlib

/-!
Insert the optimizing positive length. Divide by the remaining power of the velocity and raise both sides to the reciprocal exponent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435049.main := by
  intro n c v p hn hc hv hp h
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ : 0 < (n : ℝ) - 1 := by linarith
  have h₂ : 0 < (n : ℝ) - 2 := by linarith
  let a := (n : ℝ) / (n - 1 : ℝ)
  let b := ((n : ℝ) - 1) / ((n : ℝ) - 2)
  have hb : 0 < b := div_pos h₁ h₂
  have hab : (2 - a) * b = 1 := by
    unfold a b
    field_simp
    ring
  have hs := h (2 * ((n : ℝ) - 1) * v / p) (by positivity)
  rw [div_mul_cancel₀ _ hp.ne', show 2 * v + 2 * ((n : ℝ) - 1) * v =
    2 * (n : ℝ) * v by ring, Real.mul_rpow (by positivity) hv.le] at hs
  have he : v ^ (2 - a) ≤ c * (2 * (n : ℝ)) ^ a / (2 * ((n : ℝ) - 1)) * p := by
    rw [Real.rpow_sub hv, Real.rpow_two]
    unfold a
    field_simp at hs ⊢
    linarith
  have hr := Real.rpow_le_rpow (by positivity) he hb.le
  rw [← Real.rpow_mul hv.le, hab, Real.rpow_one, Real.mul_rpow (by positivity) hp.le] at hr
  exact hr
