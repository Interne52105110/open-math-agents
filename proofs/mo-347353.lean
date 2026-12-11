import OMAStatements.S_mo_347353
import Mathlib

/-!
Build the vector bundle core with base sets the chart domains and coordinate changes
multiplication by the given power of the jacobian cocycle. The section is given in the chart
at `x` by the Wronskian of that chart; the transformation rule says that in any other chart it
is the Wronskian of that chart, which gives continuity and analyticity. The last part is
multiplicativity of the determinant.
-/

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_347353.main := by
  intro X I _ A g jets hcont han hW
  generalize g * (g + 1) / 2 = N at hW ⊢
  obtain ⟨L, hbase, hidx, hcc⟩ : ∃ L : VectorBundleCore ℂ X ℂ I, L.baseSet = A.domain ∧
      L.indexAt = A.chartAt ∧
      ∀ i j x v, L.coordChange i j x v = A.jacobian i j x ^ N * v :=
    ⟨{ baseSet := fun i => (A.chart i).source
       isOpen_baseSet := fun i => (A.chart i).open_source
       indexAt := A.chartAt
       mem_baseSet_at := A.mem_chartAt
       coordChange := fun i j x => (A.jacobian i j x ^ N) • ContinuousLinearMap.id ℂ ℂ
       coordChange_self := fun i x hx v => by simp [A.jacobian_self i x hx]
       continuousOn_coordChange := fun i j =>
         ((A.continuousOn_jacobian i j).pow N).smul continuousOn_const
       coordChange_comp := fun i j k x hx v => by
         simp [← A.jacobian_comp i j k x hx, mul_pow, mul_assoc] },
      rfl, rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ∀ x, L.Fiber x, ∀ i x, (L.localTriv i ⟨x, s x⟩).2 =
      A.jacobian (L.indexAt x) i x ^ N * OMA.S_mo_347353.wronskian jets (L.indexAt x) x :=
    ⟨fun x => OMA.S_mo_347353.wronskian jets (L.indexAt x) x, fun i x => by
      rw [← hcc]
      rfl⟩
  have hloc : ∀ i x, x ∈ A.domain i →
      (L.localTriv i ⟨x, s x⟩).2 = OMA.S_mo_347353.wronskian jets i x := by
    intro i x hx
    rw [hs, hidx]
    exact (hW (A.chartAt x) i x ⟨A.mem_chartAt x, hx⟩).symm
  refine ⟨L, s, hbase, hcc, ?_, hloc, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_section ℂ]
    show ContinuousAt (fun y => (L.localTriv (L.indexAt x) ⟨y, s y⟩).2) x
    have hx : x ∈ (A.chart (L.indexAt x)).source := by
      rw [hidx]
      exact A.mem_chartAt x
    have hnhds := (A.chart (L.indexAt x)).open_source.mem_nhds hx
    refine ((hcont (L.indexAt x)).continuousAt hnhds).congr ?_
    filter_upwards [hnhds] with y hy
    exact (hloc _ y hy).symm
  · intro i z hz
    refine (han i z hz).congr ?_
    filter_upwards [(A.chart i).open_target.mem_nhds hz] with w hw
    exact (hloc i _ ((A.chart i).map_target hw)).symm
  · intro i j z hz
    simp_rw [hcc, mul_one]
    exact (A.analytic_jacobian i j z hz).pow N
  · intro C i x hC
    have e : OMA.S_mo_347353.wronskian (fun j y => C * jets j y) i x
        = C.det * OMA.S_mo_347353.wronskian jets i x := Matrix.det_mul _ _
    refine ⟨e, ?_⟩
    rw [e, mul_eq_zero]
    exact or_iff_right hC
