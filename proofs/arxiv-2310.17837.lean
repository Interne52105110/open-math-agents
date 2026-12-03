import OMAStatements.S_arxiv_2310_17837
import Mathlib

/-!
Let `S` be the sum. The ultrametric inequality gives `‖S‖ ≤ r⁻¹ * r⁻¹`, and since
`‖x - 1‖ < 1` the isosceles property gives `‖x‖ = 1`. Hence `S / x - S = S * (1 - x) * x⁻¹`
has norm at most `r⁻² * r ^ 2 = 1`, so `ψ` is trivial on it and `ψ (S / x) = ψ S`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17837.main := by
  intro F _ _ ψ A B x r hψ hr0 hr1 hx hA hB
  set S := ∑ i, A i.rev * B i with hS
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hx1 : ‖x - 1‖ < ‖(1 : F)‖ := by rw [norm_one]; linarith
  have hxn : ‖x‖ = 1 := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx1.ne
    rw [sub_add_cancel, norm_one] at h
    rw [h]
    exact max_eq_right (by linarith)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hxn
    exact zero_ne_one hxn
  have hSn : ‖S‖ ≤ r⁻¹ * r⁻¹ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (hA _) (hB _) (norm_nonneg _) (by positivity))
  have hd : S / x - S = S * (1 - x) * x⁻¹ := by
    linear_combination S * mul_inv_cancel₀ hx0
  have hn : ‖S / x - S‖ ≤ 1 := by
    rw [hd, norm_mul, norm_mul, norm_inv, hxn, inv_one, mul_one, norm_sub_rev]
    calc ‖S‖ * ‖x - 1‖ ≤ (r⁻¹ * r⁻¹) * r ^ 2 :=
          mul_le_mul hSn hx (norm_nonneg _) (by positivity)
      _ = 1 := by rw [← mul_inv, ← sq, inv_mul_cancel₀ (by positivity)]
  have h1 := hψ _ hn
  calc ψ (S / x) = ψ (S + (S / x - S)) := by rw [add_sub_cancel]
    _ = ψ S := by rw [AddChar.map_add_eq_mul, h1, mul_one]
