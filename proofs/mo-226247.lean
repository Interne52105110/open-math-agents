import OMAStatements.S_mo_226247
import Mathlib

/-!
The product is holomorphic in every chart, hence has constant norm by
compactness and the maximum principle. Analytic continuation prevents a
nonzero section from vanishing on an open set. Conversely take its reciprocal.
-/

open OMA.S_mo_226247 Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_226247.main := by
  intro X E ι _ _ _ _ _ _ c u cover conn unit s hs sn
  have chart (x : X) : ∃ i z, z ∈ (c i).source ∧ c i z = x := by
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,_,(c i).map_target hi,(c i).right_inv hi⟩
  have spread (P : X → Prop)
      (step : ∀ i z, z ∈ (c i).source → P (c i z) →
        ∀ w ∈ (c i).source, P (c i w)) (start : ∃ x, P x) : ∀ x, P x := by
    have cl : IsClopen {x | P x} := by
      constructor
      · rw [← isOpen_compl_iff]
        apply isOpen_iff_mem_nhds.mpr
        intro x hx
        obtain ⟨i,z,hz,rfl⟩ := chart x
        apply ((c i).eventually_nhds (fun y => ¬ P y) hz).mpr
        filter_upwards [(c i).open_source.mem_nhds hz] with w hw hp
        exact hx (step i w hw hp z hz)
      · apply isOpen_iff_mem_nhds.mpr
        intro x hx
        obtain ⟨i,z,hz,rfl⟩ := chart x
        apply ((c i).eventually_nhds P hz).mpr
        filter_upwards [(c i).open_source.mem_nhds hz] with w hw
        exact step i z hz hx w hw
    intro x
    exact (show x ∈ {y | P y} by rw [cl.eq_univ start]; exact Set.mem_univ _)
  constructor
  · rintro ⟨t,ht,y,hy⟩
    let f := fun x => s x * t x
    have an (i : ι) : AnalyticOnNhd ℂ (f ∘ c i) (c i).source := by
      intro z hz
      apply ((hs i z hz).mul (ht i z hz)).congr
      filter_upwards [(c i).open_source.mem_nhds hz] with w hw
      simp only [Function.comp_apply, Pi.mul_apply, f]
      field_simp [unit i w hw]
    have cf : Continuous f := by
      apply continuous_iff_continuousAt.mpr
      intro x
      obtain ⟨i,z,hz,rfl⟩ := chart x
      rw [ContinuousAt, ← (c i).map_nhds_eq hz, tendsto_map'_iff]
      exact (an i z hz).continuousAt
    obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cf.norm.continuousOn
    have eq : ∀ x, ‖f x‖ = ‖f a‖ := by
      refine spread (fun x => ‖f x‖ = ‖f a‖) ?_ ⟨a,rfl⟩
      intro i z hz he w hw
      have hm : IsMaxOn (norm ∘ (f ∘ c i)) (c i).source z := by
        intro v _
        exact (ha (Set.mem_univ (c i v))).trans_eq he.symm
      exact (Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (conn i)
        (c i).open_source (an i).differentiableOn hz hm hw).trans he
    intro x hx
    have zero (w : X) : f w = 0 := norm_eq_zero.mp (by
      rw [eq w, ← eq x]; simp [f,hx])
    have loc (v : X) (hv : t v ≠ 0) : ∀ᶠ w in 𝓝 v, s w = 0 := by
      obtain ⟨i,z,hz,rfl⟩ := chart v
      apply ((c i).eventually_nhds _ hz).mpr
      filter_upwards [((ht i z hz).continuousAt.eventually_ne
        (div_ne_zero hv (unit i z hz)))] with w hw
      exact (mul_eq_zero.mp (zero (c i w))).resolve_right fun h => hw (by simp [h])
    have allz : ∀ v, ∀ᶠ w in 𝓝 v, s w = 0 := by
      refine spread (fun v => ∀ᶠ w in 𝓝 v, s w = 0) ?_ ⟨y,loc y hy⟩
      intro i z hz he w hw
      have e := ((c i).eventually_nhds _ hz).mp he
      have ident := (hs i).eqOn_zero_of_preconnected_of_eventuallyEq_zero (conn i) hz
        (e.mono fun v hv => by simp [hv])
      apply ((c i).eventually_nhds _ hw).mpr
      filter_upwards [(c i).open_source.mem_nhds hw] with v hv
      exact (mul_eq_zero.mp (ident hv)).resolve_right (unit i v hv)
    obtain ⟨v,hv⟩ := sn
    exact hv (allz v).self_of_nhds
  · intro hn
    obtain ⟨x,hx⟩ := sn
    refine ⟨fun y => (s y)⁻¹, ?_, x, inv_ne_zero hx⟩
    intro i z hz
    apply ((hs i z hz).inv (mul_ne_zero (hn _) (unit i z hz))).congr
    exact Eventually.of_forall fun w => by simp [div_eq_mul_inv, mul_comm]

