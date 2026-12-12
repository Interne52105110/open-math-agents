import OMAStatements.S_mo_324533
import Mathlib

/-!
Since Φ preserves μ, μ (Φ '' G₀) = μ G₀ < ∞, so the difference Φ '' G₀ \ G₀ has measure 0.
A nonempty open set has positive measure, so it cannot be contained in that difference.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324533.main := by
  intro M _ _ μ _ Φ hΦ G₀ hG₀ hfin hsub U hU hUne hUsub
  have himg : μ (Φ '' G₀) = μ G₀ := by
    rw [← hΦ.measure_preimage_equiv, Φ.injective.preimage_image]
  have h0 : μ (Φ '' G₀ \ G₀) = 0 := by
    rw [MeasureTheory.measure_sdiff hsub hG₀.nullMeasurableSet hfin.ne, himg, tsub_self]
  exact (hU.measure_pos μ hUne).ne' (MeasureTheory.measure_mono_null hUsub h0)
