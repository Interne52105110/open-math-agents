import OMAStatements.S_mo_249372
import Mathlib

/-!
The two curves are related by the substitution (s, t) ↦ (t, s + a t), so the first two
equivalences are immediate. For the affine charts we use that the form P is homogeneous of
degree 2g+1, and at the point at infinity P 1 0 is the leading coefficient.
-/

theorem OMA.solution : type_of% @OMA.S_mo_249372.main := by
  intro K _ g a f _ P C₁ C₂
  have H : ∀ c s t : K, P (c * s) (c * t) = c ^ (2 * g + 1) * P s t := by
    intro c s t
    show ∑ i : Fin (2 * g + 2), f i * (c * s) ^ i.val * (c * t) ^ (2 * g + 1 - i.val) =
      c ^ (2 * g + 1) * ∑ i : Fin (2 * g + 2), f i * s ^ i.val * t ^ (2 * g + 1 - i.val)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi : i.val + (2 * g + 1 - i.val) = 2 * g + 1 := by
      have := i.isLt
      omega
    have e : f i * (c * s) ^ i.val * (c * t) ^ (2 * g + 1 - i.val) =
        c ^ (i.val + (2 * g + 1 - i.val)) * (f i * s ^ i.val * t ^ (2 * g + 1 - i.val)) := by
      rw [pow_add]
      ring
    rw [e, hi]
  have E : P 1 0 = f (Fin.last (2 * g + 1)) := by
    show ∑ i : Fin (2 * g + 2), f i * 1 ^ i.val * 0 ^ (2 * g + 1 - i.val) =
      f (Fin.last (2 * g + 1))
    rw [Finset.sum_eq_single (Fin.last (2 * g + 1))]
    · simp
    · intro i _ hi
      have hlt : i.val < 2 * g + 1 := by
        have h1 := i.isLt
        have h2 : i.val ≠ 2 * g + 1 := fun h => hi (Fin.ext (by rw [h, Fin.val_last]))
        omega
      rw [zero_pow (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨fun s t w => ?_, fun S T W => ?_, fun x y hxy hc => ?_, fun u v huv hc => ?_,
    fun r hr => ?_⟩
  · show w ^ 2 = (s + a * t) * P s t ↔ w ^ 2 = (s + a * t) * P ((s + a * t) - a * t) t
    rw [add_sub_cancel_right]
  · show W ^ 2 = T * P (T - a * S) S ↔ W ^ 2 = ((T - a * S) + a * S) * P (T - a * S) S
    rw [sub_add_cancel]
  · have hxy' : y ^ 2 = (x + a * 1) * P x 1 := hxy
    rw [mul_one] at hxy'
    show (y / (x + a) ^ (g + 1)) ^ 2 = 1 * P (1 - a * (1 / (x + a))) (1 / (x + a))
    have e1 : 1 - a * (1 / (x + a)) = (x + a)⁻¹ * x := by
      linear_combination -mul_inv_cancel₀ hc
    have e2 : 1 / (x + a) = (x + a)⁻¹ * 1 := by ring
    rw [e1, e2, H]
    generalize x + a = c at hc hxy' ⊢
    generalize P x 1 = Q at hxy' ⊢
    linear_combination (c⁻¹) ^ (2 * g + 2) * hxy' + ((c⁻¹) ^ (2 * g + 1) * Q) * mul_inv_cancel₀ hc
  · have huv' : v ^ 2 = (1 + a * u) * P 1 u := huv
    show (v / (1 + a * u) ^ (g + 1)) ^ 2 = 1 * P (1 - a * (u / (1 + a * u))) (u / (1 + a * u))
    have e1 : 1 - a * (u / (1 + a * u)) = (1 + a * u)⁻¹ * 1 := by
      linear_combination -mul_inv_cancel₀ hc
    have e2 : u / (1 + a * u) = (1 + a * u)⁻¹ * u := by ring
    rw [e1, e2, H]
    generalize 1 + a * u = c at hc huv' ⊢
    generalize P 1 u = Q at huv' ⊢
    linear_combination (c⁻¹) ^ (2 * g + 2) * huv' + ((c⁻¹) ^ (2 * g + 1) * Q) * mul_inv_cancel₀ hc
  · have c1 : C₁ 1 0 r := by
      show r ^ 2 = (1 + a * 0) * P 1 0
      rw [mul_zero, add_zero, one_mul, E, hr]
    have c1' : C₁ 1 0 (-r) := by
      show (-r) ^ 2 = (1 + a * 0) * P 1 0
      rw [neg_sq]
      exact c1
    have e1 : (0 / (1 + a * 0) : K) = 0 := by rw [zero_div]
    have e2 : r / (1 + a * 0) ^ (g + 1) = r := by rw [mul_zero, add_zero, one_pow, div_one]
    have d1 : C₂ 0 1 r := by
      show r ^ 2 = 1 * P (1 - a * 0) 0
      rw [mul_zero, sub_zero, one_mul, E, hr]
    have d1' : C₂ 0 1 (-r) := by
      show (-r) ^ 2 = 1 * P (1 - a * 0) 0
      rw [neg_sq]
      exact d1
    exact ⟨c1, c1', by rw [e1, e2]; exact d1, e1, e2, d1, d1'⟩
