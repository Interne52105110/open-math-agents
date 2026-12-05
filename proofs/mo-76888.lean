import OMAStatements.S_mo_76888
import Mathlib

/-!
Part 1: with `h = 1`, `k = 0` the wave product is `exp (s * I)`; along `s = ± 2πn` it equals `1`
and along `s = ± (2πn + π)` it equals `-1`, so it has no limit at `+∞` in either direction.
Part 2 (Tychonoff): all matrix-coefficient functions lie in the compact product of the closed
balls of radius `‖x‖ * ‖y‖`, so the image filter has a cluster point.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_76888.main := by
  have hw : ∀ s : ℝ, OMA.S_mo_76888.wave 1 0 s = Complex.exp (s * Complex.I) := by
    intro s
    simp only [OMA.S_mo_76888.wave, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
  have ha : Tendsto (fun n : ℕ => 2 * Real.pi * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hb : Tendsto (fun n : ℕ => 2 * Real.pi * n + Real.pi) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ha
  refine ⟨⟨1, 0, fun d hd => ?_⟩, ?_⟩
  · rintro ⟨w, hlim⟩
    have h1 : ∀ n : ℕ, OMA.S_mo_76888.wave 1 0 (d * (2 * Real.pi * n)) = 1 := by
      intro n
      rw [hw]
      rcases hd with rfl | rfl
      · exact Complex.exp_eq_one_iff.2 ⟨n, by push_cast; ring⟩
      · exact Complex.exp_eq_one_iff.2 ⟨-(n : ℤ), by push_cast; ring⟩
    have h2 : ∀ n : ℕ, OMA.S_mo_76888.wave 1 0 (d * (2 * Real.pi * n + Real.pi)) = -1 := by
      intro n
      rw [hw]
      rcases hd with rfl | rfl
      · rw [show ((1 * (2 * Real.pi * n + Real.pi) : ℝ) : ℂ) * Complex.I =
            Real.pi * Complex.I + n * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      · rw [show ((-1 * (2 * Real.pi * n + Real.pi) : ℝ) : ℂ) * Complex.I =
            Real.pi * Complex.I + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
              push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have t1 : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 w) := (hlim.comp ha).congr h1
    have t2 : Tendsto (fun _ : ℕ => (-1 : ℂ)) atTop (𝓝 w) := (hlim.comp hb).congr h2
    have e1 := tendsto_nhds_unique t1 tendsto_const_nhds
    have e2 := tendsto_nhds_unique t2 tendsto_const_nhds
    have e : (1 : ℂ) = -1 := e1.symm.trans e2
    norm_num at e
  · intro E _ _ U l _
    have hK : IsCompact (Set.pi Set.univ fun p : E × E => Metric.closedBall (0 : ℂ) (‖p.1‖ * ‖p.2‖)) :=
      isCompact_univ_pi fun p => isCompact_closedBall _ _
    have hle : map (fun t (p : E × E) => inner ℂ p.1 (U t p.2)) l ≤
        𝓟 (Set.pi Set.univ fun p : E × E => Metric.closedBall (0 : ℂ) (‖p.1‖ * ‖p.2‖)) := by
      rw [le_principal_iff, mem_map]
      refine univ_mem' fun t => ?_
      simp only [Set.mem_preimage, Set.mem_univ_pi, mem_closedBall_zero_iff]
      intro p
      calc ‖inner ℂ p.1 (U t p.2)‖ ≤ ‖p.1‖ * ‖U t p.2‖ := norm_inner_le_norm _ _
        _ = ‖p.1‖ * ‖p.2‖ := by rw [LinearIsometryEquiv.norm_map]
    obtain ⟨w, -, hw⟩ := hK.exists_clusterPt hle
    exact ⟨w, hw⟩
