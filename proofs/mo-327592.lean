import OMAStatements.S_mo_327592
import Mathlib

/-!
The diagonal image meets both axes trivially. Choose a maximal admissible submodule by the ascending chain condition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_327592.main := by
  intro R N M₁ M₂ _ _ _ _ _ _ _ _ _ i₁ i₂ h₁ h₂
  let D := LinearMap.range (i₁.prod i₂)
  let S : Set (Submodule R (M₁ × M₂)) := {L | D ≤ L ∧
    L ⊓ Submodule.prod ⊤ ⊥ = ⊥ ∧ L ⊓ Submodule.prod ⊥ ⊤ = ⊥}
  have hd : D ∈ S := by
    refine ⟨le_rfl, eq_bot_iff.mpr ?_, eq_bot_iff.mpr ?_⟩
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      have hz : i₂ x = 0 := hx.2
      have : x = 0 := h₂ (hz.trans (map_zero i₂).symm)
      simp [this]
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      have hz : i₁ x = 0 := hx.1
      have : x = 0 := h₁ (hz.trans (map_zero i₁).symm)
      simp [this]
  obtain ⟨K, hK, hm⟩ := (show WellFounded ((· > ·) :
    Submodule R (M₁ × M₂) → _ → Prop) from wellFounded_gt).has_min S ⟨D, hd⟩
  refine ⟨K, hK, ?_⟩
  intro L hL h
  by_contra hn
  exact hm L hL (lt_of_le_not_ge h hn)
