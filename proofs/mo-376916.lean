import OMAStatements.S_mo_376916
import Mathlib

/-!
(a) Push Lebesgue measure on [0,1] forward along the injective map t ↦ t • v (v ≠ 0): a probability
measure without atoms. (b) By Riesz, infinitely many disjoint balls of radius 1/2 fit in a fixed ball;
equal masses g (1/2) > 0 would make the big ball have infinite mass, contradicting g (R + 1/2) < ⊤.
-/

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_376916.main := by
  intro E _ _ _ _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hφc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    have hφ : Measurable (fun t : ℝ => t • v) := hφc.measurable
    have hinj : Function.Injective (fun t : ℝ => t • v) := smul_left_injective ℝ hv
    have hν : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
    refine ⟨Measure.map (fun t : ℝ => t • v) (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Measure.isProbabilityMeasure_map hφ.aemeasurable, fun x => ?_⟩
    rw [Measure.map_apply hφ (measurableSet_singleton x)]
    apply Set.Subsingleton.measure_zero
    intro a ha b hb
    exact hinj (ha.trans hb.symm)
  · intro hfin μ g hg h
    obtain ⟨R, f, hR, hfR, hf1⟩ := exists_seq_norm_le_one_le_norm_sub hfin
    have hdisj : Pairwise (Function.onFun Disjoint fun n => ball (f n) (1 / 2)) := by
      intro m n hmn
      rw [Function.onFun, Set.disjoint_left]
      intro y hym hyn
      rw [mem_ball] at hym hyn
      have h1 := hf1 hmn
      have h2 : dist (f m) (f n) ≤ dist (f m) y + dist y (f n) := dist_triangle _ _ _
      rw [dist_eq_norm] at h2
      rw [dist_comm] at hym
      linarith
    have hsub : (⋃ n, ball (f n) (1 / 2)) ⊆ ball (0 : E) (R + 1 / 2) := by
      refine Set.iUnion_subset fun n y hy => ?_
      rw [mem_ball] at hy ⊢
      have h2 : dist y 0 ≤ dist y (f n) + dist (f n) 0 := dist_triangle _ _ _
      rw [dist_zero_right, dist_zero_right] at h2
      rw [dist_zero_right]
      have := hfR n
      linarith
    have hU : μ (⋃ n, ball (f n) (1 / 2)) = ∑' n, μ (ball (f n) (1 / 2)) :=
      measure_iUnion hdisj fun n => measurableSet_ball
    have hsum : ∑' n, μ (ball (f n) (1 / 2)) = ⊤ := by
      have : ∀ n, μ (ball (f n) (1 / 2)) = g (1 / 2) := fun n => h _ _ (by norm_num)
      simp only [this]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (hg (1 / 2) (by norm_num)).1.ne'
    have hle := measure_mono (μ := μ) hsub
    rw [hU, hsum, h 0 (R + 1 / 2) (by linarith), top_le_iff] at hle
    exact (hg (R + 1 / 2) (by linarith)).2.ne hle
