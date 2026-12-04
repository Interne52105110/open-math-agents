import OMAStatements.S_mo_69752
import Mathlib

/-!
(1) Multiplying the i-th equation by (c i)⁻¹ and summing, the double sine sum is antisymmetric, hence
zero, so the weighted sum of derivatives is constantly n * w; its limit is Ω * ∑ (c i)⁻¹.
(2) Take Ω = 4/3, θ 0 t = 4/3 t, θ 1 t = 4/3 t + arcsin (1/(3K)).
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_69752.main := by
  refine ⟨?_, ?_⟩
  · intro n c w K Ω θ hc hd ht
    have hS : ∀ t, ∑ i, ∑ j, Real.sin (θ j t - θ i t) = 0 := by
      intro t
      have h1 : ∑ i, ∑ j, Real.sin (θ j t - θ i t) = ∑ i, ∑ j, Real.sin (θ i t - θ j t) :=
        Finset.sum_comm
      have h2 : ∑ i, ∑ j, Real.sin (θ i t - θ j t) = - ∑ i, ∑ j, Real.sin (θ j t - θ i t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Real.sin_neg, neg_sub]
      linarith
    have key : ∀ t, ∑ i, (c i)⁻¹ * deriv (θ i) t = n * w := by
      intro t
      have e : ∀ i, (c i)⁻¹ * deriv (θ i) t = w + K * ∑ j, Real.sin (θ j t - θ i t) := fun i => by
        rw [(hd i t).deriv, inv_mul_cancel_left₀ (hc i)]
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum, hS t,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hlim : Tendsto (fun t => ∑ i, (c i)⁻¹ * deriv (θ i) t) atTop
        (𝓝 (∑ i, (c i)⁻¹ * Ω)) :=
      tendsto_finsetSum _ (fun i _ => (ht i).const_mul _)
    have hconst : (fun t => ∑ i, (c i)⁻¹ * deriv (θ i) t) = fun _ => (n : ℝ) * w := funext key
    rw [hconst] at hlim
    have hEq := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [Finset.mul_sum, ← hEq]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro K hK
    have hpos : 0 < 1 / (3 * K) := div_pos one_pos (by linarith)
    have hle : 1 / (3 * K) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    obtain ⟨δ, hs⟩ : ∃ δ, Real.sin δ = 1 / (3 * K) := ⟨_, Real.sin_arcsin (by linarith) hle⟩
    have hKs : K * (1 / (3 * K)) = 1 / 3 := by
      rw [mul_one_div, div_eq_iff (by linarith : (3 * K) ≠ 0)]
      ring
    refine ⟨fun i t => t * (4 / 3) + (![0, δ] : Fin 2 → ℝ) i, 4 / 3, by norm_num, ?_⟩
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · intro t
      refine ⟨(hasDerivAt_mul_const _).add_const _, ?_⟩
      rw [Fin.sum_univ_two]
      show (4 / 3 : ℝ) = 1 * (1 + K * (Real.sin (t * (4 / 3) + 0 - (t * (4 / 3) + 0))
        + Real.sin (t * (4 / 3) + δ - (t * (4 / 3) + 0))))
      have e : t * (4 / 3) + δ - (t * (4 / 3) + 0) = δ := by ring
      rw [e, sub_self, Real.sin_zero, hs, zero_add, hKs]
      norm_num
    · intro t
      refine ⟨(hasDerivAt_mul_const _).add_const _, ?_⟩
      rw [Fin.sum_univ_two]
      show (4 / 3 : ℝ) = 2 * (1 + K * (Real.sin (t * (4 / 3) + 0 - (t * (4 / 3) + δ))
        + Real.sin (t * (4 / 3) + δ - (t * (4 / 3) + δ))))
      have e : t * (4 / 3) + 0 - (t * (4 / 3) + δ) = -δ := by ring
      rw [e, sub_self, Real.sin_zero, Real.sin_neg, hs, add_zero, mul_neg, hKs]
      norm_num
