import OMAStatements.S_mo_426090
import Mathlib

/-!
The expected occupation integrand φ s = ∫ c (X s) dP satisfies |φ s - c x| ≤ 2 C P(X s ≠ x), so
φ s → c x as s → 0+. By Fubini the expected time average is the average of φ over (0, t], which
therefore converges to c x as well.
-/

open MeasureTheory Filter Set in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_426090.main := by
  intro Ω E _ _ _ P _ X x hXm hX c hc ⟨C, hC⟩
  have hXs : ∀ s, Measurable (X s) := fun s => hXm.comp measurable_prodMk_left
  have hint : ∀ s, Integrable (fun ω => c (X s ω)) P := fun s =>
    Integrable.of_bound (hc.comp (hXs s)).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hC _)
  have h1 : ∀ s, ‖(∫ ω, c (X s ω) ∂P) - c x‖ ≤ 2 * C * P.real {ω | X s ω ≠ x} := by
    intro s
    have hA : MeasurableSet {ω | X s ω ≠ x} := (hXs s) (measurableSet_singleton x).compl
    have e : (∫ ω, c (X s ω) ∂P) - c x = ∫ ω, (c (X s ω) - c x) ∂P := by
      rw [integral_sub (hint s) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]
    calc ‖∫ ω, (c (X s ω) - c x) ∂P‖
        ≤ ∫ ω, {ω | X s ω ≠ x}.indicator (fun _ => 2 * C) ω ∂P := by
          refine norm_integral_le_of_norm_le ((integrable_const (2 * C)).indicator hA)
            (Eventually.of_forall fun ω => ?_)
          by_cases h : X s ω = x
          · have h' : ω ∉ {ω | X s ω ≠ x} := fun h' => h' h
            rw [Set.indicator_of_notMem h', h, sub_self, norm_zero]
          · rw [Set.indicator_of_mem (show ω ∈ {ω | X s ω ≠ x} from h)]
            calc ‖c (X s ω) - c x‖ ≤ ‖c (X s ω)‖ + ‖c x‖ := norm_sub_le _ _
              _ ≤ 2 * C := by linarith [hC (X s ω), hC x]
      _ = 2 * C * P.real {ω | X s ω ≠ x} := by
          rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hX.const_mul (2 * C)) (ε / 2)
    (by positivity)
  have key : ∀ s, 0 < s → s < δ → ‖(∫ ω, c (X s ω) ∂P) - c x‖ < ε / 2 := by
    intro s hs hsδ
    have := hδ' (mem_Ioi.2 hs) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsδ)
    rw [Real.dist_eq, mul_zero, sub_zero] at this
    exact (h1 s).trans_lt ((le_abs_self _).trans_lt this)
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have ht0 : 0 < t := ht
  have htd : t < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htδ
    exact htδ
  have hF : Integrable (Function.uncurry fun ω s => c (X s ω))
      (P.prod (volume.restrict (Ioc 0 t))) :=
    Integrable.of_bound (hc.comp (hXm.comp measurable_swap)).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hC _)
  have hφ : Integrable (fun s => ∫ ω, c (X s ω) ∂P) (volume.restrict (Ioc 0 t)) :=
    hF.integral_prod_right
  rw [integral_integral_swap hF]
  have e2 : ∫ s in Ioc 0 t, ((∫ ω, c (X s ω) ∂P) - c x)
      = (∫ s in Ioc 0 t, ∫ ω, c (X s ω) ∂P) - t * c x := by
    rw [integral_sub hφ (integrable_const _), setIntegral_const, Real.volume_real_Ioc, sub_zero,
      max_eq_left ht0.le, smul_eq_mul]
  have hb : ‖∫ s in Ioc 0 t, ((∫ ω, c (X s ω) ∂P) - c x)‖ ≤ ε / 2 * volume.real (Ioc 0 t) :=
    norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      (fun s hs => (key s hs.1 (hs.2.trans_lt htd)).le)
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left ht0.le, e2, Real.norm_eq_abs] at hb
  have e3 : (∫ s in Ioc 0 t, ∫ ω, c (X s ω) ∂P) / t - c x
      = ((∫ s in Ioc 0 t, ∫ ω, c (X s ω) ∂P) - t * c x) / t := by
    rw [sub_div, mul_div_cancel_left₀ _ ht0.ne']
  rw [Real.dist_eq, e3, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
  nlinarith
