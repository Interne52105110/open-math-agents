import OMAStatements.S_mo_105713
import Mathlib

/-!
At index one the identity satisfies the coefficient formula. Weight twelve
has dimension two, so its characteristic polynomial has a repeated root.
-/

open OMA.S_mo_105713 MatrixGroups Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105713.main) := by
  intro h
  have ht : IsHecke 12 1 1 := by
    intro f m
    simp
  have hs := h 12 1 Nat.one_pos 1 ht
  have hr : Module.rank ℂ (ModularForm 𝒮ℒ 12) = 1 + 1 := by
    exact (ModularForm.rank_eq_one_add_rank_cuspForm (k := 12) (by decide)
      ⟨6, rfl⟩).trans (congrArg (1 + ·) CuspForm.rank_eq_one_of_weight_eq_twelve)
  have hd : Module.finrank ℂ (ModularForm 𝒮ℒ 12) = 2 := by
    rw [Module.finrank, hr, one_add_one_eq_two]
    simp
  rw [LinearMap.charpoly_one, hd] at hs
  have hn : ¬ IsUnit (X - 1 : Polynomial ℂ) := by
    simpa using not_isUnit_X_sub_C (1 : ℂ)
  exact (by decide : (2 : ℕ) ≠ 1) (hs.of_pow hn two_ne_zero).2
