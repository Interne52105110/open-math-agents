import OMAStatements.S_mo_422596
import Mathlib

/-!
Use the singleton of the constant zero configuration. Its language has one word at every length and its point mass mixes trivially.
-/

open OMA.S_mo_422596 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_422596.main := by
  let _ : TopologicalSpace (Fin 2) := ⊥
  let _ : MeasurableSpace (ℤ → Fin 2) := borel (ℤ → Fin 2)
  let _ : BorelSpace (ℤ → Fin 2) := ⟨rfl⟩
  let z : ℤ → Fin 2 := fun _ => 0
  have hz : shift z = z := rfl
  have hm : Measurable shift := by
    apply Continuous.measurable
    exact continuous_pi fun k => continuous_apply (k + 1)
  refine ⟨{z}, ⟨Set.singleton_nonempty _, isClosed_singleton, by rw [Set.image_singleton,hz]⟩,
    ?_, ?_, Measure.dirac z, inferInstance, ?_, ⟨hm, Measure.map_dirac' hm z⟩, ?_⟩
  · intro Y hy hn _ _
    exact Set.Subset.antisymm hy (Set.singleton_subset_iff.mpr (by
      obtain ⟨x,hx⟩ := hn
      rwa [← (show x = z from hy hx)]))
  · have hc (n : ℕ) : wordComplexity {z} n = 1 := by
      have hw : words {z} n = {fun _ => 0} := by
        ext w
        constructor
        · rintro ⟨x,hx,h⟩
          obtain rfl : x = z := hx
          exact funext fun i => (h i).symm
        · intro h
          exact ⟨z,rfl,fun i => (congrFun (show w = fun _ => 0 from h) i).symm⟩
      simp [wordComplexity, hw]
    simp [hc]
  · rw [Measure.dirac_apply' _ (isClosed_singleton.measurableSet.compl)]
    simp
  · intro A B ha hb
    refine tendsto_const_nhds.congr (fun n => ?_)
    rw [Measure.dirac_apply' _ ha, Measure.dirac_apply' _ hb,
      Measure.dirac_apply' _ (ha.inter (hb.preimage (hm.iterate n)))]
    by_cases h : z ∈ A <;> by_cases k : z ∈ B <;>
      simp [Set.indicator, h, k, Function.iterate_fixed hz]
