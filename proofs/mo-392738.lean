import OMAStatements.S_mo_392738
import Mathlib

/-!
Take for the cutoff a smooth bump equal to 1 on [-2, 2]. Only the values at points ε n with
n ≤ ⌊1/ε⌋ occur, so all cut-off factors equal 1 and the sums are the plain partial sums of the
geometric series at x = -2, while f z = (1 - z)⁻¹ on the half-plane re z < 1. The partial sums
stay at distance at least 2/3 from f(-2) = 1/3, so they do not converge to it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392738.main := by
  let φ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hφ1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ t = 1 := by
    intro t h0 h1
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg h0]
    show t ≤ 2
    linarith
  refine ⟨φ, fun ε => ⌊1 / ε⌋₊, fun _ => 1, {z : ℂ | z.re < 1}, fun z => (1 - z)⁻¹, -2,
    φ.contDiff, φ.hasCompactSupport, fun t => ⟨φ.nonneg, φ.le_one⟩,
    fun t ht => hφ1 t ht.1 (by linarith [ht.2]), fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero).congr
      fun ε => by rw [Function.comp_apply, one_div]
  · exact isOpen_lt Complex.continuous_re continuous_const
  · exact (convex_halfSpace_re_lt 1).isConnected ⟨0, show (0 : ℂ).re < 1 by norm_num⟩
  · exact fun z hz => show z.re < 1 from (Complex.re_le_norm z).trans_lt hz
  · intro z hz
    have hre : (1 - z).re ≠ 0 := by
      rw [Complex.sub_re, Complex.one_re]
      exact (sub_pos.mpr hz).ne'
    have hz' : (1 - z) ≠ 0 := fun h => hre (by rw [h, Complex.zero_re])
    exact AnalyticAt.inv (analyticAt_const.sub analyticAt_id) hz'
  · intro z hz
    simp only [one_mul]
    exact hasSum_geometric_of_norm_lt_one hz
  · show (-2 : ℂ).re < 1
    norm_num
  · rw [norm_neg, Complex.norm_ofNat]
    norm_num
  · intro h
    rw [Metric.tendsto_nhds] at h
    obtain ⟨ε, hε, hpos⟩ := ((h (1 / 2) (by norm_num)).and self_mem_nhdsWithin).exists
    have hε0 : 0 < ε := hpos
    have hsum : ∑ n ∈ Finset.range (⌊1 / ε⌋₊ + 1), ((φ (ε * (n : ℝ)) : ℝ) : ℂ) * 1 * (-2 : ℂ) ^ n
        = ∑ n ∈ Finset.range (⌊1 / ε⌋₊ + 1), (-2 : ℂ) ^ n := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : (n : ℝ) ≤ 1 / ε :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans
          (Nat.floor_le (by positivity))
      rw [le_div_iff₀ hε0] at hn'
      rw [hφ1 _ (by positivity) (by linarith), Complex.ofReal_one, one_mul, one_mul]
    dsimp only at hε
    rw [hsum, geom_sum_eq (by norm_num), dist_eq_norm] at hε
    have hid : ((-2 : ℂ) ^ (⌊1 / ε⌋₊ + 1) - 1) / (-2 - 1) - (1 - -2)⁻¹
        = (-2 : ℂ) ^ (⌊1 / ε⌋₊ + 1) * (-1 / 3) := by ring
    rw [hid, norm_mul, norm_pow, norm_neg, norm_div, norm_neg, norm_one, Complex.norm_ofNat,
      Complex.norm_ofNat] at hε
    have h2 : (2 : ℝ) ≤ 2 ^ (⌊1 / ε⌋₊ + 1) :=
      le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)
    linarith
