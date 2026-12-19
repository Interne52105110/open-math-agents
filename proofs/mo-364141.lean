import OMAStatements.S_mo_364141
import Mathlib

/-!
The inner integral is ρ^2/2, so the integrand is ρ^3/4 (also at ρ = 0 where both are 0).
Hence the left side is 4 * (1/16) + (1/2)^2 = 1/2 and the right side is C/2, so C ≥ 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C hC
  have h1 : ∫ r : ℝ in 0..1, r = 1 / 2 := by
    rw [integral_id]
    norm_num
  have h2 : (fun ρ : ℝ => (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ) = fun ρ => ρ ^ 3 / 4 := by
    funext ρ
    rw [integral_id]
    rcases eq_or_ne ρ 0 with h | h
    · subst h
      simp
    · rw [div_eq_div_iff h (by norm_num)]
      ring
  have h3 : ∫ ρ : ℝ in 0..1, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ = 1 / 16 := by
    rw [h2, intervalIntegral.integral_div, integral_pow]
    norm_num
  rw [h3, h1] at hC
  norm_num at hC
  linarith
