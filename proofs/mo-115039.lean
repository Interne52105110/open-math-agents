import OMAStatements.S_mo_115039
import Mathlib

/-! Compare coefficients. Degree `0` gives `u₀ = 0`, degree `m` gives `u₁ = 1 + u₀ = 1`, and degree
`m + 1`, which `m` does not divide, gives `0 = u₁`. -/

theorem OMA.solution : type_of% @OMA.S_mo_115039.main := by
  rintro m hm ⟨u, hu⟩
  have e0 := congrArg (PowerSeries.coeff 0) hu
  have e1 := congrArg (PowerSeries.coeff m) hu
  have e2 := congrArg (PowerSeries.coeff (m + 1)) hu
  have hm0 : ¬ m ≤ 0 := by omega
  have hnd : ¬ m ∣ m + 1 := by
    intro h
    have h1 : m ∣ 1 := (Nat.dvd_add_right (dvd_refl m)).mp h
    have h2 := Nat.le_of_dvd one_pos h1
    omega
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_X_pow_mul', if_pos (dvd_zero m), if_neg hm0,
    Nat.zero_div] at e0
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_X_pow_mul', if_pos (dvd_refl m),
    if_pos (le_refl m), Nat.div_self (show 0 < m by omega), Nat.sub_self, map_add, e0,
    PowerSeries.coeff_zero_one, add_zero] at e1
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_X_pow_mul', if_neg hnd,
    if_pos (Nat.le_add_right m 1), Nat.add_sub_cancel_left, map_add, e1, PowerSeries.coeff_one,
    if_neg one_ne_zero, zero_add] at e2
  exact zero_ne_one e2
