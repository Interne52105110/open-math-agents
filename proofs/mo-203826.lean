import OMAStatements.S_mo_203826
import Mathlib

/-!
Every subsequence has an almost everywhere convergent subsequence, so
dominated convergence applies after multiplication. Powers of a tent
function give the required continuous example.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_203826.main := by
  constructor
  · intro α _ μ f hf φ M hi hb ht
    have hm : TendstoInMeasure μ φ atTop 0 := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
        (fun n => (hi n).aestronglyMeasurable) aestronglyMeasurable_zero
      have eq (n : ℕ) : eLpNorm (φ n - 0) 1 μ =
          ENNReal.ofReal (∫ x, |φ n x| ∂μ) := by
        rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
        simp only [Real.norm_eq_abs]
      simp only [eq]
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, _, hms⟩ := (hm.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => f x * φ (ns (ms n)) x) (f := fun _ => (0 : ℝ))
      (fun x => ‖f x‖ * M)
      (fun n => hf.aestronglyMeasurable.mul (hi _).aestronglyMeasurable)
      (hf.norm.mul_const M)
      (fun n => ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs (φ _ x)]
        exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _))
      (by
        filter_upwards [hms] with x hx
        simpa using hx.const_mul (f x))
    simpa only [integral_zero] using h
  · let t : ℝ → ℝ := fun x => max (1 - |x|) 0
    have ct : Continuous t := by unfold t; fun_prop
    have pos (x : ℝ) : 0 ≤ t x := le_max_right _ _
    have small (x : ℝ) : t x ≤ 1 := max_le (sub_le_self _ (abs_nonneg x)) zero_le_one
    have out (x : ℝ) (hx : x ∉ Set.Icc (-1 : ℝ) 1) : t x = 0 := by
      have h : ¬ |x| ≤ 1 := fun h => hx (abs_le.mp h)
      exact max_eq_right (sub_nonpos.mpr (le_of_not_ge h))
    have cs : HasCompactSupport t :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (show Function.support t ⊆ Set.Icc (-1) 1 from fun x hx =>
          Classical.byContradiction fun h => hx (out x h))
    let φ : ℕ → ℝ → ℝ := fun n x => t x ^ (n + 1)
    have cp (n : ℕ) : Continuous (φ n) := ct.pow _
    have bd (n : ℕ) (x : ℝ) : |φ n x| ≤ t x := by
      unfold φ
      rw [abs_of_nonneg (pow_nonneg (pos x) _), pow_succ]
      exact mul_le_of_le_one_left (pos x) (pow_le_one₀ (pos x) (small x))
    have it : Integrable t volume := ct.integrable_of_hasCompactSupport cs
    refine ⟨φ, cp, fun n => it.mono' (cp n).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bd n x),
      fun n x hx => by simp [φ, out x hx], fun n x => (bd n x).trans (small x),
      fun n => by simp [φ, t], ?_⟩
    have h := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun n x => |φ n x|) (f := fun _ => (0 : ℝ)) t
      (fun n => (cp n).abs.aestronglyMeasurable) it
      (fun n => ae_of_all _ fun x => by simpa using bd n x)
      (by
        have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
        filter_upwards [hn] with x hx
        have lt : t x < 1 := max_lt (sub_lt_self _ (abs_pos.mpr hx)) zero_lt_one
        have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (pos x) lt).mul_const (t x)
        simpa [φ, pow_succ] using lim.abs)
    simpa only [integral_zero] using h
