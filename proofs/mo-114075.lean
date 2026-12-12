import OMAStatements.S_mo_114075
import Mathlib

/-!
Take `F x = ∫ t in a..x, f t`. It vanishes at `a`, is continuous on `[a, b]`
(`intervalIntegral.continuousOn_primitive_interval'`), and by the fundamental theorem of
calculus has derivative `f x` at every interior point, where `f` is continuous.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114075.main := by
  intro a b hab f hf
  refine ⟨fun x => ∫ t in a..x, f t, intervalIntegral.integral_same, ?_, ?_⟩
  · have h := intervalIntegral.continuousOn_primitive_interval'
      (hf.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hab.le] at h
  · intro x hx
    exact intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Set.Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ((hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))
