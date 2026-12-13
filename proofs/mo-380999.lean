import OMAStatements.S_mo_380999
import Mathlib

/-!
Singletons give the individual G-delta sets. Enumerate the rationals and use countable measurability.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380999.main := by
  intro X _ _ _ A h
  have ha (q : ℚ) : IsGδ (A q) := by
    simpa using h {q} isCompact_singleton
  let e := (Denumerable.eqv ℚ).symm
  exact ⟨⟨fun n => A (e n), fun n => ha (e n), (e.surjective.iUnion_comp A).symm⟩,
    MeasurableSet.iUnion fun q => (ha q).measurableSet⟩
