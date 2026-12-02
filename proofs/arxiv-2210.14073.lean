import OMAStatements.S_arxiv_2210_14073
import Mathlib

/-!
Tangent-line inequality for the convex function `t ↦ t ^ (1 - b)` (from Bernoulli's inequality):
`u ^ (1 - b) - (b - 1) u ^ (-b) (v - u) ≤ v ^ (1 - b)` for `u, v > 0`. With `x = j + k + 1` it gives
`F j - F (j + 1) ≤ x ^ (-b)` and `(x + 1) ^ (-b) ≤ F j - F (j + 1)`, where `F j = x ^ (1 - b) / (b - 1)`.
Telescoping, with `F N → 0`, gives the lower bound `F 0` and the upper bound `x₀ ^ (-b) + F 0`.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  have hb1 : 0 < b - 1 := by linarith
  refine ⟨1 + 1 / (b - 1), add_pos one_pos (one_div_pos.mpr hb1), ?_⟩
  intro k
  dsimp only
  have tang : ∀ u v : ℝ, 0 < u → 0 < v →
      u ^ (1 - b) - (b - 1) * u ^ (-b) * (v - u) ≤ v ^ (1 - b) := by
    intro u v hu hv
    have huv : 0 < u / v := div_pos hu hv
    have hB := one_add_mul_self_le_rpow_one_add (s := u / v - 1) (by linarith) hb.le
    rw [show 1 + (u / v - 1) = u / v by ring, Real.div_rpow hu.le hv.le,
      div_eq_mul_inv (u ^ b), ← Real.rpow_neg hv.le] at hB
    have e2 : u ^ (1 - b) = u * u ^ (-b) := by
      rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
    have e2' : v ^ (1 - b) = v * v ^ (-b) := by
      rw [sub_eq_add_neg, Real.rpow_add hv, Real.rpow_one]
    have e3 : u ^ b * u ^ (-b) = 1 := by
      rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
    have h5 : v * u ^ (-b) * (1 + b * (u / v - 1)) ≤ v * u ^ (-b) * (u ^ b * v ^ (-b)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have hvu : v * (u / v) = u := mul_div_cancel₀ u hv.ne'
    have h6 : v * u ^ (-b) * (1 + b * (u / v - 1)) = u ^ (-b) * (v + b * (u - v)) := by
      linear_combination (b * u ^ (-b)) * hvu
    have h7 : v * u ^ (-b) * (u ^ b * v ^ (-b)) = v * v ^ (-b) := by
      linear_combination (v * v ^ (-b)) * e3
    rw [e2, e2']
    linarith
  have hcast : ∀ j : ℕ, (((j + k + 1 : ℕ) : ℝ)) = (j : ℝ) + k + 1 := by
    intro j
    push_cast
    ring
  have htail : ∑' j : ℕ, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) = ∑' j : ℕ, ((j : ℝ) + k + 1) ^ (-b) := by
    refine tsum_congr fun j => ?_
    rw [hcast, Real.rpow_neg (by positivity), one_div]
  rw [htail]
  have hs : Summable (fun j : ℕ => ((j : ℝ) + k + 1) ^ (-b)) := by
    have hs0 := (summable_nat_add_iff (k + 1)).mpr (Real.summable_one_div_nat_rpow.mpr hb)
    have e : (fun j : ℕ => ((j : ℝ) + k + 1) ^ (-b)) =
        fun n : ℕ => 1 / ((n + (k + 1) : ℕ) : ℝ) ^ b := by
      funext j
      have hc : ((j + (k + 1) : ℕ) : ℝ) = (j : ℝ) + k + 1 := by
        push_cast
        ring
      rw [hc, one_div, Real.rpow_neg (by positivity)]
    rw [e]
    exact hs0
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ i, F i = ((i : ℝ) + k + 1) ^ (1 - b) / (b - 1) :=
    ⟨_, fun _ => rfl⟩
  have hFnn : ∀ i, 0 ≤ F i := fun i => by
    rw [hF]
    exact div_nonneg (Real.rpow_nonneg (by positivity) _) hb1.le
  have hlow : ∀ j : ℕ, F j - F (j + 1) ≤ ((j : ℝ) + k + 1) ^ (-b) := by
    intro j
    rw [hF, hF]
    push_cast
    have hx : 0 < (j : ℝ) + k + 1 := by positivity
    have h := tang ((j : ℝ) + k + 1) ((j : ℝ) + k + 1 + 1) hx (by linarith)
    rw [show (j : ℝ) + k + 1 + 1 - ((j : ℝ) + k + 1) = 1 by ring, mul_one] at h
    rw [show (j : ℝ) + 1 + k + 1 = (j : ℝ) + k + 1 + 1 by ring, ← sub_div, div_le_iff₀ hb1]
    linarith
  have hup : ∀ j : ℕ, (((j + 1 : ℕ) : ℝ) + k + 1) ^ (-b) ≤ F j - F (j + 1) := by
    intro j
    rw [hF, hF]
    push_cast
    have hx : 0 < (j : ℝ) + k + 1 := by positivity
    have h := tang ((j : ℝ) + k + 1 + 1) ((j : ℝ) + k + 1) (by linarith) hx
    rw [show (j : ℝ) + k + 1 - ((j : ℝ) + k + 1 + 1) = -1 by ring] at h
    rw [show (j : ℝ) + 1 + k + 1 = (j : ℝ) + k + 1 + 1 by ring, ← sub_div, le_div_iff₀ hb1]
    linarith
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) + k + 1) atTop atTop :=
      tendsto_atTop_mono (fun N => by linarith) tendsto_natCast_atTop_atTop
    have h2 := ((tendsto_rpow_neg_atTop hb1).comp h1).div_const (b - 1)
    rw [zero_div] at h2
    refine Tendsto.congr (fun N => ?_) h2
    rw [hF, Function.comp_apply, neg_sub]
  have hpart : ∀ N : ℕ, F 0 - F N ≤ ∑' j : ℕ, ((j : ℝ) + k + 1) ^ (-b) := by
    intro N
    rw [← Finset.sum_range_sub' F N]
    exact (Finset.sum_le_sum fun j _ => hlow j).trans
      (hs.sum_le_tsum _ (fun j _ => by positivity))
  have hF0 : F 0 = 1 / (b - 1) * ((k : ℝ) + 1) ^ (1 - b) := by
    rw [hF]
    push_cast
    rw [zero_add]
    ring
  constructor
  · have h := le_of_tendsto' (tendsto_const_nhds.sub hlim) hpart
    rw [sub_zero, hF0] at h
    exact h
  · rw [hs.tsum_eq_zero_add]
    have hrest : ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) + k + 1) ^ (-b) ≤ F 0 := by
      refine Real.tsum_le_of_sum_range_le (fun j => by positivity) (fun N => ?_)
      refine (Finset.sum_le_sum fun j _ => hup j).trans ?_
      rw [Finset.sum_range_sub' F N]
      linarith [hFnn N]
    have h0 : ((k : ℝ) + 1) ^ (-b) ≤ ((k : ℝ) + 1) ^ (1 - b) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        (by linarith)
    simp only [Nat.cast_zero, zero_add]
    rw [hF0] at hrest
    have e : (1 + 1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b) =
        ((k : ℝ) + 1) ^ (1 - b) + 1 / (b - 1) * ((k : ℝ) + 1) ^ (1 - b) := by ring
    rw [e]
    linarith
