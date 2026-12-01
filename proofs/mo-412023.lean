import OMAStatements.S_mo_412023

/-!
In a commutative group every commutator is trivial, so every commutator subgroup is trivial, and
`derivedSeries G (m + 1)` is a commutator subgroup.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  have hc : ∀ H₁ H₂ : Subgroup G, ⁅H₁, H₂⁆ = ⊥ := fun H₁ H₂ =>
    le_bot_iff.mp (Subgroup.commutator_le.mpr fun g₁ _ g₂ _ => by
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [derivedSeries_succ, hc, Subgroup.mem_bot]
