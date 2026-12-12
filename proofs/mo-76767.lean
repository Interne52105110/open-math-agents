import OMAStatements.S_mo_76767
import Mathlib

/-!
A section gives surjectivity. Replacing the range by the whole space
in rank-nullity gives both the dimension formula and its obstruction.
-/

open OMA.S_mo_76767 Module in
theorem OMA.solution : type_of% @OMA.S_mo_76767.main := by
  intro K _ X _ _ _ Y _ _ _ f
  have sur : (∃ s : Y →ₗ[K] X, f ∘ₗ s = LinearMap.id) → Function.Surjective f := by
    rintro ⟨s, hs⟩ y
    exact ⟨s y, LinearMap.congr_fun hs y⟩
  have rank := f.finrank_range_add_finrank_ker
  constructor
  · intro hs
    have h := sur hs
    have e := rank
    rw [LinearMap.range_eq_top.mpr h, finrank_top] at e
    exact ⟨h, by omega, by omega⟩
  · intro hlt
    have hn : ¬ Function.Surjective f := by
      intro h
      have e := rank
      rw [LinearMap.range_eq_top.mpr h, finrank_top] at e
      omega
    exact ⟨hn, fun hs => hn (sur hs)⟩
