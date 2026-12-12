import OMAStatements.S_mo_158132
import Mathlib

/-!
Project the closed fixed point relation along a compact interval. Rational points form a countable dense set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_158132.main := by
  constructor
  · intro X _ _ Φ hΦ a b S
    have hs : IsClosed S := by
      let T := Set.Icc a b
      let f : T × X → X := fun p => Φ (p.1, p.2)
      have hf : Continuous f := hΦ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      have e : S = Prod.snd '' {p : T × X | f p = p.2} := by
        ext x
        constructor
        · rintro ⟨t, ht, he⟩
          exact ⟨(⟨t, ht⟩, x), he, rfl⟩
        · rintro ⟨⟨t, y⟩, he, rfl⟩
          exact ⟨t, t.property, he⟩
      rw [e]
      exact isClosedMap_snd_of_compactSpace _ (isClosed_eq hf continuous_snd)
    exact ⟨hs, fun hd x => (show x ∈ closure S from hd x) |> fun h => by rwa [hs.closure_eq] at h⟩
  · exact ⟨Rat.denseRange_cast, (Set.countable_range _).measure_zero _⟩
