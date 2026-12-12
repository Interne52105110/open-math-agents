import OMAStatements.S_mo_308070
import Mathlib

/-!
T₀: two distinct full-measure sets differ at some `r`, and the subbasic open set
`{X | r ∈ X}` separates them.
Not T₁: every open set is upward closed for inclusion (induction on `GenerateOpen`). The
complement of the closed point `{ℝ}` is open and contains `ℝ \ {0}`, hence contains `ℝ`.
-/

open OMA.S_mo_308070 in
theorem OMA.solution : type_of% @OMA.S_mo_308070.main := by
  let _ : TopologicalSpace FullMeasureSet := fullMeasureTopology
  have up : ∀ U : Set FullMeasureSet,
      TopologicalSpace.GenerateOpen (Set.range fun r : ℝ => {X : FullMeasureSet | r ∈ X.1}) U →
      ∀ X Y : FullMeasureSet, X.1 ⊆ Y.1 → X ∈ U → Y ∈ U := by
    intro U hU
    induction hU with
    | basic s hs =>
      obtain ⟨r, rfl⟩ := hs
      intro X Y hXY hX
      exact hXY hX
    | univ =>
      intro _ _ _ _
      trivial
    | inter s t _ _ ihs iht =>
      intro X Y hXY hX
      exact ⟨ihs X Y hXY hX.1, iht X Y hXY hX.2⟩
    | sUnion S _ ih =>
      intro X Y hXY hX
      obtain ⟨s, hs, hXs⟩ := hX
      exact ⟨s, hs, ih s hs X Y hXY hXs⟩
  constructor
  · constructor
    intro x y h
    rw [inseparable_iff_forall_isOpen] at h
    apply Subtype.ext
    ext r
    exact h {X : FullMeasureSet | r ∈ X.1}
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨r, rfl⟩)
  · intro hT
    let X0 : FullMeasureSet := (⟨{0}ᶜ, by
      rw [compl_compl]
      exact (Set.countable_singleton (0 : ℝ)).measure_zero _⟩ :
        {S : Set ℝ // MeasureTheory.volume Sᶜ = 0})
    let Y0 : FullMeasureSet := (⟨Set.univ, by
      rw [Set.compl_univ]
      exact MeasureTheory.measure_empty⟩ :
        {S : Set ℝ // MeasureTheory.volume Sᶜ = 0})
    have hc : IsClosed ({Y0} : Set FullMeasureSet) := isClosed_singleton
    have hX0 : X0 ∈ ({Y0} : Set FullMeasureSet)ᶜ := by
      intro h
      rw [Set.mem_singleton_iff] at h
      have h0 : (0 : ℝ) ∈ Y0.1 := Set.mem_univ 0
      rw [← h] at h0
      exact h0 (Set.mem_singleton 0)
    exact up _ hc.isOpen_compl X0 Y0 (Set.subset_univ _) hX0 rfl
