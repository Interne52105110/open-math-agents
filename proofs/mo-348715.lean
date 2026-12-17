import OMAStatements.S_mo_348715
import Mathlib

/-!
Thickened indicators of a countable closed generating system separate measures.
Weight their integrals to embed affinely in Hilbert space and project there.
-/

open MeasureTheory Set TopologicalSpace BoundedContinuousFunction Metric Filter OMA.S_mo_348715 in
open scoped NNReal ENNReal BoundedContinuousFunction in
theorem OMA.solution : type_of% @OMA.S_mo_348715.main := by
  classical
  intro E _ _ _ m _
  obtain ⟨B, hc, -, hb⟩ := exists_countable_basis E
  let _ : Countable B := hc.to_subtype
  let S (t : Finset B) : Set E := ⋂ i ∈ t, (i.val)ᶜ
  have closed (t : Finset B) : IsClosed (S t) :=
    isClosed_iInter fun i => isClosed_iInter fun _ => (hb.isOpen i.property).isClosed_compl
  have gen : m = MeasurableSpace.generateFrom (range S) := by
    apply le_antisymm
    · have h : m = MeasurableSpace.generateFrom B := BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom
      rw [h]
      apply MeasurableSpace.generateFrom_le
      intro U hU
      have hh : @MeasurableSet E (MeasurableSpace.generateFrom (range S)) Uᶜ := by
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨{⟨U,hU⟩}, by simp only [S, Finset.mem_singleton, iInter_iInter_eq_left]⟩
      simpa only [compl_compl] using hh.compl
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨t,rfl⟩
      exact (closed t).measurableSet
  have piS : IsPiSystem (range S) := by
    rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ _
    exact ⟨t ∪ u, by ext x; simp only [S, mem_iInter, Finset.mem_union, mem_inter_iff]; grind⟩
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have pos (n : ℕ) : 0 < δ n := by unfold δ; positivity
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset B × ℕ)
  let g (n : ℕ) := thickenedIndicator (pos (e n).2) (S (e n).1)
  let f (n : ℕ) : E →ᵇ ℝ :=
    ⟨⟨fun x => g n x, NNReal.continuous_coe.comp (g n).continuous⟩, (g n).map_bounded'⟩
  let w (n : ℕ) : ℝ := (1/2 : ℝ)^n / (‖f n‖ + 1)
  have wp (n : ℕ) : 0 < w n := by unfold w; positivity
  let a (μ : ProbabilityMeasure E) (n : ℕ) := w n * ∫ x, f n x ∂μ.toMeasure
  have bound (μ : ProbabilityMeasure E) (n : ℕ) : ‖a μ n‖ ≤ (1/2 : ℝ)^n := by
    unfold a
    rw [norm_mul, Real.norm_of_nonneg (wp n).le]
    calc
      _ ≤ w n * (‖f n‖ + 1) := mul_le_mul_of_nonneg_left
        ((f n).norm_integral_le_norm μ.toMeasure |>.trans (by linarith)) (wp n).le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have hs : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have mem (μ : ProbabilityMeasure E) : Memℓp (a μ) 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hs
    intro n
    exact (pow_le_of_le_one (norm_nonneg _) ((bound μ n).trans
      (pow_le_one₀ (by norm_num) (by norm_num))) (by decide : 2 ≠ 0)).trans (bound μ n)
  let F : ProbabilityMeasure E → lp (fun _ : ℕ => ℝ) 2 := fun μ => ⟨a μ, mem μ⟩
  have cont : Continuous F := by
    have eq : F = fun μ => ∑' n, lp.single (E := fun _ : ℕ => ℝ) 2 n (a μ n) :=
      funext fun μ => (lp.hasSum_single (by norm_num) (F μ)).tsum_eq.symm
    rw [eq]
    refine continuous_tsum (fun n => ?_) hs (fun n μ => ?_)
    · exact (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) n).continuous.comp
        (continuous_const.mul (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f n)))
    · rw [lp.norm_single (by norm_num)]
      exact bound μ n
  have inj : Function.Injective F := by
    intro μ ν h
    apply ProbabilityMeasure.toMeasure_injective
    refine Measure.ext_of_generateFrom_of_iUnion (range S) (fun _ => univ) gen piS
      (iUnion_const univ) (fun _ => ⟨∅, by simp only [S, Finset.notMem_empty, iInter_false, iInter_univ]⟩) (fun _ => measure_ne_top _ _) ?_
    rintro _ ⟨t,rfl⟩
    have lim (ρ : ProbabilityMeasure E) :=
      tendsto_integral_thickenedIndicator_of_isClosed ρ.toMeasure (closed t) pos
        tendsto_one_div_add_atTop_nhds_zero_nat
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    refine tendsto_nhds_unique (lim μ) ((lim ν).congr' (Eventually.of_forall fun j => ?_))
    obtain ⟨n, hn⟩ := he (t,j)
    have hh : a ν n = a μ n := congrArg (fun z : lp (fun _ : ℕ => ℝ) 2 => z n) h.symm
    have hh' := mul_left_cancel₀ (wp n).ne' hh
    simpa [f, g, hn] using hh'
  refine ⟨MetricSpace.induced F inj inferInstance, ?_, ?_⟩
  · exact (cont.comp continuous_fst).dist (cont.comp continuous_snd)
  intro Q θ ne compact cv
  have convex : Convex ℝ (F '' Q) := by
    rintro _ ⟨μ,hμ,rfl⟩ _ ⟨ν,hν,rfl⟩ b c hb' hc' hbc
    let r : ℝ≥0 := ⟨b,hb'⟩
    let s : ℝ≥0 := ⟨c,hc'⟩
    have hrs : r + s = 1 := NNReal.eq hbc
    refine ⟨_, cv hμ hν r s hrs, ?_⟩
    apply lp.ext
    funext n
    change w n * (∫ x, f n x ∂((r : ℝ≥0∞) • μ.toMeasure + (s : ℝ≥0∞) • ν.toMeasure)) =
      (r : ℝ) * a μ n + (s : ℝ) * a ν n
    rw [integral_add_measure (((f n).integrable μ.toMeasure).smul_measure (ENNReal.coe_ne_top (r := r)))
      (((f n).integrable ν.toMeasure).smul_measure (ENNReal.coe_ne_top (r := s))),
      integral_smul_measure, integral_smul_measure]
    simp only [a, ENNReal.coe_toReal, smul_eq_mul]
    ring
  obtain ⟨_, ⟨p,hp,rfl⟩, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (ne.image F) (compact.image cont).isComplete convex (F θ)
  refine ⟨p,hp,fun μ hμ => ?_⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero convex (mem_image_of_mem F hp)).mp hmin
    (F μ) (mem_image_of_mem F hμ)
  change dist (F p) (F θ) ^ 2 + dist (F μ) (F p) ^ 2 ≤ dist (F μ) (F θ) ^ 2
  have hθ : dist (F p) (F θ) = ‖F θ - F p‖ := by rw [dist_comm, dist_eq_norm]
  have hμ : dist (F μ) (F p) = ‖F μ - F p‖ := by rw [dist_eq_norm]
  have hθμ : dist (F μ) (F θ) = ‖(F θ - F p) - (F μ - F p)‖ := by
    rw [dist_comm (F μ) (F θ), dist_eq_norm]
    congr 1
    abel
  rw [hθ, hμ, hθμ]
  conv => rhs; rw [norm_sub_sq_real]
  linarith
