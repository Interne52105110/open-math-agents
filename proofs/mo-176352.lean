import OMAStatements.S_mo_176352
import Mathlib

/-!
Multiplying by time recovers the logarithm. Use dominated convergence for decay.
For growth the increasing sets on which the norm stays above a fixed bound
eventually cover almost every outcome.
-/

open Filter MeasureTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_176352.main := by
  intro Ω E _ _ μ _ u lam h
  have he (ω : Ω) (hp : ∀ t : ℝ, 0 ≤ t → 0 < ‖u t ω‖) :
      (fun t : ℝ => Real.exp (Real.log ‖u t ω‖ / t * t)) =ᶠ[atTop]
        (fun t => ‖u t ω‖) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_mul_cancel₀ _ ht.ne', Real.exp_log (hp t ht.le)]
  constructor
  · intro hn
    have hz : ∀ᵐ ω ∂μ, Tendsto (fun t => u t ω) atTop (𝓝 0) := by
      filter_upwards [h] with ω hw
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact (Real.tendsto_exp_atBot.comp
        (hw.2.neg_mul_atTop hn tendsto_id)).congr' (he ω hw.1)
    refine ⟨hz, ?_⟩
    intro f C hf hb hm
    have hi := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (F := fun t ω => f (u t ω)) (f := fun _ => f 0)
      (fun _ => C) (Eventually.of_forall hm)
      (Eventually.of_forall fun t => Eventually.of_forall fun ω => hb (u t ω))
      (integrable_const C) (hz.mono fun _ hw => (hf.tendsto 0).comp hw)
    simpa using hi
  · intro tight
    by_contra! hp
    obtain ⟨M, hM⟩ := tight (1 / 2) (by norm_num)
    let A (n : ℕ) := {ω : Ω | ∀ t : ℝ, (n : ℝ) ≤ t → M < ‖u t ω‖}
    have ha : Monotone A := by
      intro i j hij ω hw t ht
      exact hw t ((Nat.cast_le.mpr hij).trans ht)
    have hu : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, A n := by
      filter_upwards [h] with ω hw
      have ht : Tendsto (fun t => ‖u t ω‖) atTop atTop :=
        (Real.tendsto_exp_atTop.comp
          (hw.2.pos_mul_atTop hp tendsto_id)).congr' (he ω hw.1)
      obtain ⟨b, hb⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop M))
      obtain ⟨n, hn⟩ := exists_nat_gt b
      exact Set.mem_iUnion.mpr ⟨n, fun t htn => hb t (hn.le.trans htn)⟩
    have hl : μ (⋃ n, A n) ≤ 1 / 2 := by
      rw [ha.measure_iUnion]
      exact iSup_le fun n => (measure_mono
        (show A n ⊆ {ω | M < ‖u n ω‖} from fun _ hw => hw n le_rfl)).trans
          (hM n (Nat.cast_nonneg n))
    have hu' : (⋃ n, A n) =ᵐ[μ] Set.univ := by
      filter_upwards [hu] with ω hw
      exact propext ⟨fun _ => trivial, fun _ => hw⟩
    rw [measure_congr hu', measure_univ] at hl
    exact (show (1 / 2 : ENNReal) < 1 by norm_num).not_ge hl
