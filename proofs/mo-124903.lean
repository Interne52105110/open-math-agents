import OMAStatements.S_mo_124903
import Mathlib

/-!
On a set of small measure the L² bound controls the L¹ norms
by a factor of the square root of the measure. Apply Vitali convergence
and the contraction inequality for conditional expectation.
-/

open MeasureTheory Filter in
open scoped ENNReal NNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_124903.main := by
  intro Ω m P _ m₁ _ D d hD hd hbound hlim hmean
  obtain ⟨C, hC⟩ := hbound
  have hui : UnifIntegrable D 1 P := by
    intro ε hε
    let a := 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal
    have ha : 0 < a := by norm_num [a]
    have ht : Tendsto (fun x : ℝ => (C : ℝ≥0∞) * ENNReal.ofReal x ^ a)
        (𝓝[>] 0) (𝓝 0) :=
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (show (C : ℝ≥0∞) ≠ ∞ from ENNReal.coe_ne_top) ha).comp
        (by simpa using (ENNReal.continuous_ofReal.continuousWithinAt
          (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto)
    obtain ⟨δ, hδ, he⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
    refine ⟨δ, hδ, ?_⟩
    intro n s hs hμ
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
      (hD n).1.restrict).trans ?_
    rw [Measure.restrict_apply_univ]
    exact (mul_le_mul ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC n))
      (ENNReal.rpow_le_rpow hμ ha.le) bot_le bot_le).trans he.le
  have ht := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hD n).1) (hd.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hui hlim
  apply (eLpNorm_eq_zero_iff integrable_condExp.1 (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)).mp
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards with n
  have hm := condExp_sub ((hD n).integrable (by norm_num)) (hd.integrable (by norm_num)) m₁
  have he : P[D n - d | m₁] =ᵐ[P] -P[d | m₁] := by
    filter_upwards [hm, hmean n] with x hx hx'
    simp only [Pi.sub_apply, hx', Pi.zero_apply, zero_sub, Pi.neg_apply] at hx ⊢
    exact hx
  have hb := eLpNorm_condExp_le_eLpNorm (μ := P) (m := m₁) (D n - d) (le_refl 1)
  rw [eLpNorm_congr_ae he, eLpNorm_neg] at hb
  exact hb
