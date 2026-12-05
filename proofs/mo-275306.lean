import OMAStatements.S_mo_275306
import Mathlib

/-!
Both integrals are computed by `integral_rpow` (the exponents are > -1), the values at 0
vanish, and N * N^(1-alpha) = N^(2-alpha). The rest is a field identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro alpha N ha0 ha1 hN
  have h1 : (1 - alpha) ≠ 0 := by linarith
  have h2 : (2 - alpha) ≠ 0 := by linarith
  have e1 : ∫ x in (0 : ℝ)..N, x ^ (-alpha) = N ^ (1 - alpha) / (1 - alpha) := by
    rw [integral_rpow (Or.inl (by linarith)), show -alpha + 1 = 1 - alpha by ring,
      Real.zero_rpow h1, sub_zero]
  have e2 : ∫ x in (0 : ℝ)..N, x ^ (1 - alpha) = N ^ (2 - alpha) / (2 - alpha) := by
    rw [integral_rpow (Or.inl (by linarith)), show 1 - alpha + 1 = 2 - alpha by ring,
      Real.zero_rpow h2, sub_zero]
  have e3 : N ^ (2 - alpha) = N * N ^ (1 - alpha) := by
    rw [show 2 - alpha = 1 + (1 - alpha) by ring, Real.rpow_add hN, Real.rpow_one]
  rw [e1, e2, e3, eq_div_iff (mul_ne_zero h1 h2)]
  have hu : (1 - alpha) * (1 - alpha)⁻¹ = 1 := mul_inv_cancel₀ h1
  have hv : (2 - alpha) * (2 - alpha)⁻¹ = 1 := mul_inv_cancel₀ h2
  linear_combination (N * N ^ (1 - alpha) * (2 - alpha)) * hu -
    (N * N ^ (1 - alpha) * (1 - alpha)) * hv
