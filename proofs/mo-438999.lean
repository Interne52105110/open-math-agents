import OMAStatements.S_mo_438999
import Mathlib

/-!
Bound each absolute logarithm by a constant and a translated real logarithm.
Translations only enlarge the needed integration interval by the root bound.
Apply the product integrability criterion to the measurable factorization.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_438999.main := by
  intro m d V R M a b f u α hV hfin hR hM ha hu hα hU hA hf
  let I := Icc (-R) R
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure (Fin m → ℝ) := volume.restrict V
  have hν : IsFiniteMeasure ν := by
    constructor
    simpa [ν] using hfin
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let T := R + M
  let L := fun t : ℝ => |Real.log t|
  let K := ∫ t in Icc (-T) T, L t
  let B := L a + L b + ∑ _j : Fin d, L T
  let C := (∫ _t, B ∂μ) + ∑ _j : Fin d, K
  have htI : -R ≤ R := by linarith
  have shift (c : ℝ) (hc : |c| ≤ M) :
      Integrable (fun t => L (t-c)) μ ∧ (∫ t, L (t-c) ∂μ) ≤ K := by
    have hl (x y : ℝ) : IntervalIntegrable L volume x y :=
      (intervalIntegral.intervalIntegrable_log' (a := x) (b := y)).abs
    constructor
    · apply (intervalIntegrable_iff_integrableOn_Icc_of_le htI).mp
      simpa only [sub_add_cancel] using (hl (-R-c) (R-c)).comp_sub_right c
    · unfold μ I K
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htI,
        intervalIntegral.integral_comp_sub_right L, intervalIntegral.integral_of_le (show -R-c ≤ R-c by linarith),
        integral_Icc_eq_integral_Ioc]
      apply setIntegral_mono_set (hl (-T) T).1 (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      obtain ⟨hlc,huc⟩ := abs_le.mp hc
      exact (Ioc_subset_Ioc (by unfold T; linarith) (by unfold T; linarith)).eventuallyLE
  let F := fun p : (Fin m → ℝ) × ℝ =>
    Real.log ‖u p * ∏ j, ((p.2 : ℂ) - α j p.1)‖
  have hF : Measurable F := by unfold F; fun_prop
  have mul (z w : ℂ) : L ‖z*w‖ ≤ L ‖z‖ + L ‖w‖ := by
    by_cases hz : z = 0
    · simp [hz,L]
    by_cases hw : w = 0
    · simp [hw,L]
    unfold L
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw)]
    exact abs_add_le _ _
  have bound (x y z : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
      L y ≤ L x + L z := by
    unfold L
    apply abs_le.mpr
    constructor
    · linarith [Real.log_le_log hx hxy, neg_le_abs (Real.log x),abs_nonneg (Real.log z)]
    · linarith [Real.log_le_log (hx.trans_le hxy) hyz, le_abs_self (Real.log z),abs_nonneg (Real.log x)]
  have slices (x : Fin m → ℝ) (hx : x ∈ V) :
      Integrable (fun t => F (x,t)) μ ∧ (∫ t, ‖F (x,t)‖ ∂μ) ≤ C := by
    let g := fun (j : Fin d) (t : ℝ) => L (t - (α j x).re)
    have hg (j : Fin d) := shift (α j x).re ((Complex.abs_re_le_norm _).trans (hA j x hx))
    have gi (j : Fin d) : Integrable (g j) μ := (hg j).1
    have gs : Integrable (fun t => ∑ j, g j t) μ :=
      integrable_finsetSum _ (fun j _ => gi j)
    have bi : Integrable (fun _ : ℝ => B) μ := integrable_const _
    have maj : ∀ᵐ t ∂μ, ‖F (x,t)‖ ≤ B + ∑ j, g j t := by
      have avoid : ∀ᵐ t ∂μ, ∀ j, t ≠ (α j x).re := by
        apply ae_all_iff.mpr
        intro j
        exact ae_iff.mpr (by simp)
      filter_upwards [avoid,ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with t hn hti
      let z := fun j => (t : ℂ) - α j x
      have est (j : Fin d) : L ‖z j‖ ≤ L T + g j t := by
        have lo : |t - (α j x).re| ≤ ‖z j‖ := by
          simpa [z] using Complex.abs_re_le_norm (z j)
        have up : ‖z j‖ ≤ T := by
          apply (norm_sub_le _ _).trans
          rw [Complex.norm_real,Real.norm_eq_abs]
          exact add_le_add (abs_le.mpr hti) (hA j x hx)
        have e := bound _ _ _ (abs_pos.mpr (sub_ne_zero.mpr (hn j))) lo up
        simpa [g,L,Real.log_abs,add_comm] using e
      have prod (s : Finset (Fin d)) : L ‖∏ j ∈ s, z j‖ ≤ ∑ j ∈ s, (L T + g j t) := by
        induction s using Finset.induction_on with
        | empty => simp [L]
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj,Finset.sum_insert hj]
          exact (mul _ _).trans (add_le_add (est j) ih)
      obtain ⟨hl,hh⟩ := hU (x,t) ⟨hx,hti⟩
      rw [Real.norm_eq_abs]
      unfold B
      rw [add_assoc (L a + L b), ← Finset.sum_add_distrib]
      exact (mul _ _).trans (add_le_add (bound _ _ _ ha hl hh) (prod _))
    have fi : Integrable (fun t => F (x,t)) μ :=
      (bi.add gs).mono' (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable maj
    refine ⟨fi,(integral_mono_ae fi.norm (bi.add gs) maj).trans ?_⟩
    change (∫ t, B + ∑ j, g j t ∂μ) ≤ C
    rw [integral_add bi gs, integral_finsetSum _ (fun j _ => gi j)]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => (hg j).2)
  constructor
  · refine ⟨max C 0,le_max_right _ _,fun x hx => ?_⟩
    have eq : (fun t => F (x,t)) =ᵐ[μ] (fun t => Real.log ‖f (x,t)‖) := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with t h
      rw [hf (x,t) ⟨hx,h⟩]
    refine ⟨(slices x hx).1.congr eq,?_⟩
    have h := (slices x hx).2.trans (le_max_left C 0)
    have en : (fun t => ‖F (x,t)‖) =ᵐ[μ] (fun t => ‖Real.log ‖f (x,t)‖‖) := by
      filter_upwards [eq] with t ht using congrArg norm ht
    rw [integral_congr_ae en] at h
    simpa only [Real.norm_eq_abs] using h
  · have fi : Integrable F (ν.prod μ) := by
      apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
      constructor
      · filter_upwards [ae_restrict_mem (μ := volume) hV] with x hx using (slices x hx).1
      · apply (integrable_const C).mono' hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        filter_upwards [ae_restrict_mem (μ := volume) hV] with x hx
        rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact (slices x hx).2
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    apply fi.congr
    unfold ν μ
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hV.prod measurableSet_Icc)] with p hp
    rw [hf p hp]
