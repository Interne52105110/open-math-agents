import OMAStatements.S_mo_70444
import Mathlib

/-!
For a > 0, a / (a + s) * s tends to a as s → ∞. Multiplying the identity by s ^ n and by s ^ α
shows that, for s > 0, s ^ (n - α) equals the product of the c i / (c i + s) * s divided by
(lam / (lam + s) * s) ^ α, which tends to the positive number (∏ c i) / lam ^ α. But since α is
not an integer, s ^ (n - α) tends either to +∞ (n > α) or to 0 (n < α): contradiction.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_70444.main := by
  intro lam α hlam _ hnint n c hc H
  have hlim : ∀ a : ℝ, 0 < a → Tendsto (fun s : ℝ => a / (a + s) * s) atTop (𝓝 a) := by
    intro a ha
    have h1 : Tendsto (fun s : ℝ => a / (a / s + 1)) atTop (𝓝 (a / (0 + 1))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds)
        (by norm_num)
    rw [zero_add, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-a ^ 2) * (mul_inv_cancel₀ hs.ne')
  have hF : Tendsto (fun s : ℝ => ∏ i, (c i / (c i + s) * s)) atTop (𝓝 (∏ i, c i)) :=
    tendsto_finsetProd (f := fun i s => c i / (c i + s) * s) _ fun i _ => hlim (c i) (hc i)
  have hG : Tendsto (fun s : ℝ => (lam / (lam + s) * s) ^ α) atTop (𝓝 (lam ^ α)) :=
    (hlim lam hlam).rpow_const (Or.inl hlam.ne')
  have hP : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc i
  have hL : 0 < (∏ i, c i) / lam ^ α := div_pos hP (Real.rpow_pos_of_pos hlam α)
  have hQ : Tendsto (fun s : ℝ => (∏ i, (c i / (c i + s) * s)) / (lam / (lam + s) * s) ^ α)
      atTop (𝓝 ((∏ i, c i) / lam ^ α)) := hF.div hG (Real.rpow_pos_of_pos hlam α).ne'
  have hS : Tendsto (fun s : ℝ => s ^ ((n : ℝ) - α)) atTop (𝓝 ((∏ i, c i) / lam ^ α)) := by
    refine hQ.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hne : (lam / (lam + s)) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← H s hs,
      Real.mul_rpow (by positivity) hs.le, Real.rpow_sub hs, Real.rpow_natCast,
      mul_div_mul_left _ _ hne]
  have hn : (n : ℝ) ≠ α := fun h => hnint ⟨n, h.symm⟩
  rcases lt_or_gt_of_ne hn with h | h
  · have h0 := tendsto_rpow_neg_atTop (sub_pos.2 h)
    rw [neg_sub] at h0
    exact hL.ne' (tendsto_nhds_unique hS h0)
  · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_atTop (sub_pos.2 h)) _ hS
