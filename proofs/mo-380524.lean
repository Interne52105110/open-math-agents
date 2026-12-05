import OMAStatements.S_mo_380524
import Mathlib

/-! The order of `a * b` divides `4 = 2 ^ 2`, so it is `4` as soon as `(a * b) ^ 2 ≠ 1`. If
`(a * b) ^ 2 = 1` then `a * b = (a * b)⁻¹ = b⁻¹ * a⁻¹ = b * a`, since `a` and `b` are involutions:
this contradicts the hypothesis. -/

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact hb)
  have hnot : ¬ (a * b) ^ 2 ^ 1 = 1 := by
    intro h
    have h2 : (a * b) ^ 2 = 1 := h
    rw [pow_two] at h2
    have h3 : a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left h2
    apply hab
    rw [h3, mul_inv_rev, ha', hb']
  exact orderOf_eq_prime_pow (p := 2) (n := 1) hnot h4
