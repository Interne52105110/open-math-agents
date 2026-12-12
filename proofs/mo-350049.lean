import OMAStatements.S_mo_350049
import Mathlib

/-!
Recover the cardinality by adding one to the number of units, then use finite field uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350049.main := by
  intro K L _ _ _ _
  constructor
  · rintro ⟨e⟩
    refine ⟨FiniteField.ringEquivOfCardEq ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_eq_card_units_add_one K, Nat.card_eq_card_units_add_one L,
      Nat.card_congr e.toEquiv]
  · rintro ⟨e⟩
    exact ⟨Units.mapEquiv e.toMulEquiv⟩
