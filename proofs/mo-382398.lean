import OMAStatements.S_mo_382398
import Mathlib

/-!
The integrand `K t s * F (x s)` is nonnegative on `[0, t]`, so the interval integral is nonnegative
and `x t = x₀ + (integral) ≥ x₀`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382398.main := by
  intro K F x x₀ t ht hK hF hx
  rw [hx]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg ht fun s hs => mul_nonneg (hK s hs) (hF s hs))
