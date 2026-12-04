import OMAStatements.S_mo_153645
import Mathlib

/-!
Localization preserves injectivity and surjectivity, and conversely a linear map that is
bijective after localizing at every maximal ideal is bijective; both are in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_153645.main := by
  intro A B _ _ f
  constructor
  · intro hf p _
    exact ⟨LocalizedModule.map_injective p.primeCompl f hf.1,
      LocalizedModule.map_surjective p.primeCompl f hf.2⟩
  · intro h
    exact bijective_of_localized_maximal f h
