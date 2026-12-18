import OMAStatements.S_mo_445349
import Mathlib

/-!
Constant factors give solutions: for `v = c` (extended by the constant `c`) the Schouten form is
`g₀ / 2`, so the relative eigenvalues are all `λ_c = (2 c^(4/(n-2)))⁻¹ > 0`, which lies in the
positive orthant, a convex (hence preconnected) subset of `{σ_k > 0}` containing `1`, so it lies
in `Γ_k`. Then `K_c = choose n k * λ_c ^ k` is constant. A kernel would give
`c = (∫ G x y dμ) * K_c` for `c = 1` and `c = 2`, forcing `K_2 = 2 K_1`, while `K_2 < K_1`.
-/

open MeasureTheory in
open OMA.S_mo_445349 in
theorem OMA.solution : type_of% @OMA.S_mo_445349.main := by
  intro n k hn hk hkn μ hK
  obtain ⟨G, hG⟩ := hK
  have hpos : Convex ℝ (Set.univ.pi (fun _ : Fin n => Set.Ioi (0 : ℝ))) :=
    convex_pi (fun _ _ => convex_Ioi 0)
  have hsub : Set.univ.pi (fun _ : Fin n => Set.Ioi (0 : ℝ)) ⊆ {l | 0 < sigma k l} := by
    intro l hl
    rw [Set.mem_univ_pi] at hl
    show 0 < ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, l i
    obtain ⟨s, hs⟩ := (Finset.powersetCard_nonempty (s := (Finset.univ : Finset (Fin n)))).2
      (by simpa using hkn)
    exact Finset.sum_pos (fun s _ => Finset.prod_pos (fun i _ => hl i)) ⟨s, hs⟩
  have hgam : ∀ l : Fin n → ℝ, (∀ i, 0 < l i) → l ∈ gamma n k := by
    intro l hl
    exact hpos.isPreconnected.subset_connectedComponentIn
      (Set.mem_univ_pi.2 (fun _ => (one_pos : (0 : ℝ) < 1))) hsub (Set.mem_univ_pi.2 hl)
  have hsig : ∀ c : ℝ, sigma k (fun _ : Fin n => c) = (n.choose k : ℝ) * c ^ k := by
    intro c
    have h : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ _i ∈ s, c = c ^ k := by
      intro s hs
      rw [Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]
    simp only [sigma]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsol : ∀ c : ℝ, 0 < c →
      Solves (n := n) k (fun _ => sigma k (fun _ : Fin n => (2 * metricScale n c)⁻¹))
        (fun _ => c) := by
    intro c hc
    have hm : 0 < metricScale n c := Real.rpow_pos_of_pos hc _
    have hmul : metricScale n c * (2 * metricScale n c)⁻¹ = 2⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hm.ne', mul_one]
    refine ⟨fun _ => hc, fun _ => c, contDiff_const, fun _ => rfl, fun p => ?_⟩
    have : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hr : Module.finrank ℝ (Tangent p) = n :=
      Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)
    refine ⟨(stdOrthonormalBasis ℝ (Tangent p)).reindex (finCongr hr),
      fun _ => (2 * metricScale n c)⁻¹, fun i j => ?_, hgam _ (fun _ => by positivity), rfl⟩
    show schouten (fun _ => c) p _ _ = metricScale n c * (2 * metricScale n c)⁻¹ * _
    rw [hmul]
    have hz : ‖(fderiv ℝ (fun _ : Ambient n => c) (p : Ambient n)).comp (Tangent p).subtypeL‖
        = 0 := by
      rw [fderiv_const_apply, ContinuousLinearMap.zero_comp]
      exact ContinuousLinearMap.opNorm_zero
    simp only [schouten, hz]
    simp
    ring
  have x : Sphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hn2 : (0 : ℝ) < 4 / ((n : ℝ) - 2) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_pos (by norm_num)
    linarith
  have hm1 : metricScale n 1 = 1 := Real.one_rpow _
  have hm2 : 1 < metricScale n 2 := Real.one_lt_rpow (by norm_num) hn2
  have h1 := (hG _ _ (hsol 1 one_pos) x).2
  have h2 := (hG _ _ (hsol 2 two_pos) x).2
  beta_reduce at h1 h2
  rw [integral_mul_const, hsig] at h1 h2
  rw [hm1] at h1
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hl2 : 0 < (2 * metricScale n 2)⁻¹ := by positivity
  have hlt : (2 * metricScale n 2)⁻¹ < (2 * 1 : ℝ)⁻¹ := by
    apply inv_strictAnti₀ (by norm_num)
    linarith
  have hpow := pow_lt_pow_left₀ hlt hl2.le (by omega : k ≠ 0)
  have hk1 : 0 < (n.choose k : ℝ) * (2 * 1 : ℝ)⁻¹ ^ k := by positivity
  have hk2 : (n.choose k : ℝ) * (2 * metricScale n 2)⁻¹ ^ k < (n.choose k : ℝ) * (2 * 1 : ℝ)⁻¹ ^ k :=
    mul_lt_mul_of_pos_left hpow hch
  have e : (n.choose k : ℝ) * (2 * metricScale n 2)⁻¹ ^ k
      = 2 * ((n.choose k : ℝ) * (2 * 1 : ℝ)⁻¹ ^ k) := by
    linear_combination ((n.choose k : ℝ) * (2 * metricScale n 2)⁻¹ ^ k) * h1
      - ((n.choose k : ℝ) * (2 * 1 : ℝ)⁻¹ ^ k) * h2
  linarith
