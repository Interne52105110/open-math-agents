import OMAStatements.S_mo_231729
import Mathlib

/-!
The section map is weakly measurable: against elements of the span this follows from the
measurability of `K`, and density plus pointwise limits extend it to every vector. The norm of
`s x - y` is then a measurable expression in `K (x, x)` and `⟪s x, y⟫`, and preimages of closed
sets are zero sets of countable infima of such distances (separability), so the section map is
measurable. It is bounded by `sqrt M`, hence integrable for finite measures. The identities follow
from `integral_inner` (integrals commute with inner products) and Fubini for the bounded kernel.
-/

open MeasureTheory TopologicalSpace in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_231729.main := by
  intro X E _ _ _ _ _ _ _ s hspan K hK hKm hb
  obtain ⟨M, hM⟩ := hb
  have hsec : ∀ y, Measurable fun x => K (x, y) := fun y =>
    hKm.comp (measurable_id.prodMk measurable_const)
  have hdiag : Measurable fun x => K (x, x) := hKm.comp (measurable_id.prodMk measurable_id)
  have hspanm : ∀ e ∈ Submodule.span ℝ (Set.range s), Measurable fun x => ⟪s x, e⟫ := by
    intro e he
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨y, rfl⟩ := he
      have h : (fun x => ⟪s x, s y⟫) = fun x => K (x, y) := funext fun x => (hK x y).symm
      rw [h]
      exact hsec y
    | zero =>
      simp only [inner_zero_right]
      exact measurable_const
    | add a b _ _ ha hb =>
      simp only [inner_add_right]
      exact ha.add hb
    | smul c a _ ha =>
      simp only [real_inner_smul_right]
      exact ha.const_mul c
  have hweak : ∀ e, Measurable fun x => ⟪s x, e⟫ := by
    intro e
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hspan e)
    exact measurable_of_tendsto_metrizable (f := fun n x => ⟪s x, u n⟫)
      (fun n => hspanm (u n) (hu n))
      (tendsto_pi_nhds.2 fun x => tendsto_const_nhds.inner hlim)
  have hnorm : ∀ y, Measurable fun x => ‖s x - y‖ := by
    intro y
    have h : (fun x => ‖s x - y‖) = fun x => Real.sqrt (K (x, x) - 2 * ⟪s x, y⟫ + ‖y‖ ^ 2) := by
      funext x
      rw [hK, real_inner_self_eq_norm_sq, ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]
    rw [h]
    exact Real.continuous_sqrt.measurable.comp
      ((hdiag.sub ((hweak y).const_mul 2)).add measurable_const)
  have hmeas : Measurable s := by
    apply measurable_of_isClosed
    intro C hC
    obtain ⟨D, hDC, hDc, hCD⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace C).exists_countable_dense_subset
    have hcl : closure D = C := subset_antisymm (closure_minimal hDC hC) hCD
    have hset : s ⁻¹' C = (fun x => Metric.infEDist (s x) D) ⁻¹' {0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [← Metric.mem_closure_iff_infEDist_zero, hcl]
    have hm : Measurable fun x => Metric.infEDist (s x) D := by
      refine Measurable.biInf (f := fun y x => edist (s x) y) D hDc fun y _ => ?_
      have h : (fun x => edist (s x) y) = fun x => ENNReal.ofReal ‖s x - y‖ :=
        funext fun x => by rw [edist_dist, dist_eq_norm]
      rw [h]
      exact (hnorm y).ennreal_ofReal
    rw [hset]
    exact hm (measurableSet_singleton 0)
  have hint : ∀ m : Measure X, IsFiniteMeasure m → Integrable s m := by
    intro m hm
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.sqrt M) (ae_of_all _ fun x => ?_)
    rw [← Real.sqrt_sq (norm_nonneg (s x))]
    refine Real.sqrt_le_sqrt ?_
    rw [← real_inner_self_eq_norm_sq, ← hK]
    exact (le_abs_self _).trans (hM _)
  have hKint : ∀ m n : Measure X, IsFiniteMeasure m → IsFiniteMeasure n →
      Integrable K (m.prod n) := by
    intro m n hm hn
    refine Integrable.of_bound hKm.aestronglyMeasurable M (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hM p
  have hin : ∀ m : Measure X, IsFiniteMeasure m → ∀ b : E,
      ⟪∫ x, s x ∂m, b⟫ = ∫ x, ⟪s x, b⟫ ∂m := by
    intro m hm b
    calc ⟪∫ x, s x ∂m, b⟫ = ⟪b, ∫ x, s x ∂m⟫ := real_inner_comm _ _
      _ = ∫ x, ⟪b, s x⟫ ∂m := (integral_inner (hint m hm) b).symm
      _ = ∫ x, ⟪s x, b⟫ ∂m := integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  refine ⟨fun μ => ⟨hint μ.toJordanDecomposition.posPart inferInstance,
    hint μ.toJordanDecomposition.negPart inferInstance⟩, fun μ ν => ⟨?_, ?_⟩⟩
  · have hpt : ∀ x, ⟪s x, OMA.S_mo_231729.signedIntegral ν s⟫ =
        OMA.S_mo_231729.signedIntegral ν (fun y => K (x, y)) := by
      intro x
      calc ⟪s x, OMA.S_mo_231729.signedIntegral ν s⟫
          = ⟪s x, (∫ y, s y ∂ν.toJordanDecomposition.posPart) -
              ∫ y, s y ∂ν.toJordanDecomposition.negPart⟫ := rfl
        _ = ⟪∫ y, s y ∂ν.toJordanDecomposition.posPart, s x⟫ -
              ⟪∫ y, s y ∂ν.toJordanDecomposition.negPart, s x⟫ := by
            rw [inner_sub_right, real_inner_comm (s x), real_inner_comm (s x)]
        _ = (∫ y, K (x, y) ∂ν.toJordanDecomposition.posPart) -
              ∫ y, K (x, y) ∂ν.toJordanDecomposition.negPart := by
            rw [hin ν.toJordanDecomposition.posPart inferInstance,
              hin ν.toJordanDecomposition.negPart inferInstance]
            simp only [hK, real_inner_comm (s x)]
        _ = OMA.S_mo_231729.signedIntegral ν (fun y => K (x, y)) := rfl
    have e1 : ∀ m : Measure X, IsFiniteMeasure m →
        ⟪∫ x, s x ∂m, OMA.S_mo_231729.signedIntegral ν s⟫ =
          ∫ x, OMA.S_mo_231729.signedIntegral ν (fun y => K (x, y)) ∂m := by
      intro m hm
      rw [hin m hm]
      exact integral_congr_ae (ae_of_all _ hpt)
    calc ⟪OMA.S_mo_231729.signedIntegral μ s, OMA.S_mo_231729.signedIntegral ν s⟫
        = ⟪(∫ x, s x ∂μ.toJordanDecomposition.posPart) -
            ∫ x, s x ∂μ.toJordanDecomposition.negPart,
            OMA.S_mo_231729.signedIntegral ν s⟫ := rfl
      _ = (∫ x, OMA.S_mo_231729.signedIntegral ν (fun y => K (x, y))
              ∂μ.toJordanDecomposition.posPart) -
            ∫ x, OMA.S_mo_231729.signedIntegral ν (fun y => K (x, y))
              ∂μ.toJordanDecomposition.negPart := by
          rw [inner_sub_left, e1 μ.toJordanDecomposition.posPart inferInstance,
            e1 μ.toJordanDecomposition.negPart inferInstance]
      _ = _ := rfl
  · have e2 : ∀ m : Measure X, IsFiniteMeasure m →
        ∫ x, OMA.S_mo_231729.signedIntegral ν (fun y => K (x, y)) ∂m =
          (∫ p, K p ∂(m.prod ν.toJordanDecomposition.posPart)) -
            ∫ p, K p ∂(m.prod ν.toJordanDecomposition.negPart) := by
      intro m hm
      have h1 := hKint m ν.toJordanDecomposition.posPart hm inferInstance
      have h2 := hKint m ν.toJordanDecomposition.negPart hm inferInstance
      rw [integral_prod K h1, integral_prod K h2]
      exact integral_sub h1.integral_prod_left h2.integral_prod_left
    calc OMA.S_mo_231729.signedIntegral μ (fun x => OMA.S_mo_231729.signedIntegral ν
          (fun y => K (x, y)))
        = (∫ x, OMA.S_mo_231729.signedIntegral ν (fun y => K (x, y))
              ∂μ.toJordanDecomposition.posPart) -
            ∫ x, OMA.S_mo_231729.signedIntegral ν (fun y => K (x, y))
              ∂μ.toJordanDecomposition.negPart := rfl
      _ = ((∫ p, K p ∂(μ.toJordanDecomposition.posPart.prod ν.toJordanDecomposition.posPart)) -
            ∫ p, K p ∂(μ.toJordanDecomposition.posPart.prod ν.toJordanDecomposition.negPart)) -
          ((∫ p, K p ∂(μ.toJordanDecomposition.negPart.prod ν.toJordanDecomposition.posPart)) -
            ∫ p, K p ∂(μ.toJordanDecomposition.negPart.prod ν.toJordanDecomposition.negPart)) := by
          rw [e2 μ.toJordanDecomposition.posPart inferInstance,
            e2 μ.toJordanDecomposition.negPart inferInstance]
      _ = _ := rfl
