import OMAStatements.S_arxiv_2312_14875
import Mathlib

/-!
With the linfty operator norm the matrices form a complex Banach algebra. If the powers tend
to zero, some power has norm below one, and the spectral radius is at most the root of that
norm. Conversely Gelfand's formula gives a number below one dominating the k-th root of the
norm of G ^ k for large k, so the norms are squeezed by a geometric sequence.
-/

open scoped Matrix.Norms.Operator in
open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14875.main := by
  intro n G
  constructor
  · intro h
    have h0 : Tendsto (fun k : ℕ => ‖G ^ k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds one_pos))
    have hN' : ‖G ^ (N + 1)‖ < 1 := hN (N + 1) (by omega)
    have h1 : ‖G ^ (N + 1)‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
      exact hN'
    have h2 := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ G N
    rw [nnnorm_one, ENNReal.coe_one, ENNReal.one_rpow, mul_one] at h2
    refine h2.trans_lt (ENNReal.rpow_lt_one (ENNReal.coe_lt_one_iff.mpr h1) ?_)
    positivity
  · intro h
    obtain ⟨ρ, hrρ, hρ1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hρ1' : (ρ : ℝ) < 1 := by
      have := ENNReal.coe_lt_one_iff.mp hρ1
      exact_mod_cast this
    have hg := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius G
    have hev : ∀ᶠ k : ℕ in atTop, ‖G ^ k‖ ≤ (ρ : ℝ) ^ k := by
      filter_upwards [hg.eventually (gt_mem_nhds hrρ), eventually_ge_atTop 1] with k hk hk1
      have hk0 : k ≠ 0 := by omega
      rw [one_div] at hk
      have h3 := pow_le_pow_left₀ (by positivity) hk.le k
      rw [ENNReal.rpow_inv_natCast_pow hk0] at h3
      have h4 : ‖G ^ k‖₊ ≤ ρ ^ k := by exact_mod_cast h3
      have h5 := NNReal.coe_le_coe.mpr h4
      rwa [coe_nnnorm, NNReal.coe_pow] at h5
    exact squeeze_zero_norm' hev (tendsto_pow_atTop_nhds_zero_of_lt_one ρ.coe_nonneg hρ1')
