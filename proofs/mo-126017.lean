import OMAStatements.S_mo_126017
import Mathlib

/-!
The constraint gives acc = c q - k v^2/q with k = (alpha-1)/2; integrating and using the
normalisations yields c = k S. Pointwise, the second-derivative integrand equals c times the
integrand of R, so the second derivative is -2 c I, and the claim follows by algebra.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_126017.main := by
  intro X _ μ α t c q v acc p dp R hα hq _ hqi hvi hq1 hacc hcon b w hR hRR
  have hacc' : ∀ x, acc x = c * q x - (α-1)/2 * (v x ^ 2 / q x) := fun x => by
    linarith [hcon x]
  have hint : (∫ x, (c * q x - (α-1)/2 * (v x ^ 2 / q x)) ∂μ) = ∫ x, acc x ∂μ := by
    congr 1
    funext x
    exact (hacc' x).symm
  rw [integral_sub (hqi.const_mul c) (hvi.const_mul _), integral_const_mul,
    integral_const_mul, hacc] at hint
  have hb1 : b - 1 = (α-1)/2 := by
    show (1+α)/2 - 1 = (α-1)/2
    ring
  have key : ∀ x, w x * (q x ^ (b-1) * acc x + (b-1) * q x ^ (b-2) * v x ^ 2)
      = c * (w x * q x ^ b) := by
    intro x
    have hqx := (hq x).ne'
    have h1 : q x ^ (b-1) = q x ^ b / q x := Real.rpow_sub_one hqx b
    have h2 : q x ^ (b-2) = q x ^ b / q x ^ 2 := by
      rw [Real.rpow_sub (hq x), Real.rpow_two]
    rw [h1, h2, hacc' x, hb1]
    linear_combination (w x * q x ^ b * c) * (mul_inv_cancel₀ hqx)
  have hI : (∫ x, w x * (q x ^ (b-1) * acc x + (b-1) * q x ^ (b-2) * v x ^ 2) ∂μ)
      = c * ∫ x, w x * q x ^ b ∂μ := by
    rw [← integral_const_mul]
    congr 1
    exact funext key
  have h1a : 1 + α ≠ 0 := by
    intro h
    apply hα
    have : α = -1 := by linarith
    rw [this]
    norm_num
  rw [hRR, hI, hR]
  linear_combination (-2 * ∫ x, w x * q x ^ b ∂μ) * hint
    + (2 * c * ∫ x, w x * q x ^ b ∂μ) * hq1
    + (-(1-α) * (∫ x, v x ^ 2 / q x ∂μ) * ∫ x, w x * q x ^ b ∂μ) * (mul_inv_cancel₀ h1a)
