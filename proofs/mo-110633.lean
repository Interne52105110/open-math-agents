import OMAStatements.S_mo_110633
import Mathlib

/-!
Separate the two values by a real threshold. The indicator of a closed singleton supplies the counterexample.
-/

theorem OMA.solution : type_of% @OMA.S_mo_110633.main := by
  have op : ∀ (X : Type) [TopologicalSpace X] (u v : X → ℝ),
      LowerSemicontinuous u → UpperSemicontinuous v → IsOpen {x | v x < u x} := by
    intro X _ u v hu hv
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨r, hr, hr'⟩ := exists_between (show v x < u x from hx)
    filter_upwards [hv x r hr, hu x r hr'] with y hy hy' using lt_trans hy hy'
  refine ⟨fun X _ u v hu hv => ⟨op X u v hu hv, fun _ h => max_eq_left (le_of_lt h)⟩, ?_, ?_⟩
  · intro X _ u v f hf hv h
    exact ⟨fun k => op X _ _ (hf k).lowerSemicontinuous hv,
      fun x hx => Set.mem_iInter.mpr fun k => lt_of_lt_of_le hx (h k x)⟩
  · refine ⟨Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ)), fun _ => 0,
      isClosed_singleton.upperSemicontinuous_indicator zero_le_one,
      continuous_const.upperSemicontinuous, ?_⟩
    have he : {x : ℝ | 0 < Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ)) x} = {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [hx]
    rw [he]
    exact not_isOpen_singleton _
