import OMAStatements.S_mo_195892
import Mathlib

/-!
Take `f v` the indicator of the singleton `{v}` and `Z` the indicator of `V`.
Each `f v` is measurable with integral `μ {v} = 0`; the supremum over `v ∈ V` of
`f v x` is `1` on `V` and `0` off `V` (V is nonempty since it is not measurable).
Then `{x | 0 < Z x} = V` is not measurable, so neither is `Z`.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_195892.main := by
  intro Ω _ _ μ _ _ V hV
  have hne : V.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hV MeasurableSet.empty
  obtain ⟨v0, hv0⟩ := hne
  have hZset : {x | 0 < V.indicator (fun _ => (1 : ℝ)) x} = V := by
    ext x
    by_cases hx : x ∈ V
    · simp [hx]
    · simp [hx]
  refine ⟨fun v => ({(v : Ω)} : Set Ω).indicator (fun _ => (1 : ℝ)),
    V.indicator (fun _ => (1 : ℝ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact measurable_const.indicator (measurableSet_singleton _)
  · intro v x
    by_cases hx : x = (v : Ω)
    · simp [hx]
    · simp [hx]
  · intro v
    rw [integral_indicator_const _ (measurableSet_singleton _)]
    simp [measureReal_def, measure_singleton]
  · intro x
    by_cases hx : x ∈ V
    · refine ⟨?_, fun b hb => ?_⟩
      · rintro _ ⟨v, rfl⟩
        by_cases hxv : x = (v : Ω)
        · simp [hxv]
        · simp [hxv, hx]
      · simpa [hx] using hb ⟨⟨x, hx⟩, rfl⟩
    · have hne : ∀ v : V, x ≠ (v : Ω) := fun v h => hx (h ▸ v.2)
      refine ⟨?_, fun b hb => ?_⟩
      · rintro _ ⟨v, rfl⟩
        simp [hne v, hx]
      · simpa [hx, hne ⟨v0, hv0⟩] using hb ⟨⟨v0, hv0⟩, rfl⟩
  · intro hZ
    exact hV (hZset ▸ measurableSet_lt measurable_const hZ)
  · intro h
    exact hV (hZset ▸ h)
