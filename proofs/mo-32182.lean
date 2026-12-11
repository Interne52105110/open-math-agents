import OMAStatements.S_mo_32182
import Mathlib

/-!
Given the simulation property, let γ p be the set of all pairs (label pair, state pair) whose
first components form a move of the first state and whose second components form a move of the
second state: the first projection is onto by the simulation property. Conversely a move of x
is the first projection of some element of γ (x, y), whose second projection is the answer.
-/

theorem OMA.solution : type_of% @OMA.S_mo_32182.main := by
  intro A C δ Q R _
  constructor
  · intro h
    refine ⟨fun p => {t | (t.1.val.1, t.2.val.1) ∈ δ p.val.1 ∧
      (t.1.val.2, t.2.val.2) ∈ δ p.val.2}, ?_, ?_⟩
    · intro p
      ext ⟨a, x'⟩
      constructor
      · rintro ⟨t, ht, hEq⟩
        rw [← hEq]
        exact ht.1
      · intro hax
        obtain ⟨b, y', hby, hQ, hR⟩ := h p.property hax
        exact ⟨(⟨(a, b), hQ⟩, ⟨(x', y'), hR⟩), ⟨hax, hby⟩, rfl⟩
    · intro p
      rintro _ ⟨t, ht, rfl⟩
      exact ht.2
  · rintro ⟨γ, h1, h2⟩ x y hxy a x' hax
    obtain ⟨t, ht, hEq⟩ := (h1 ⟨(x, y), hxy⟩).symm.subset hax
    have hE := Prod.mk.inj hEq
    have h2' := h2 ⟨(x, y), hxy⟩ ⟨t, ht, rfl⟩
    refine ⟨t.1.val.2, t.2.val.2, h2', ?_, ?_⟩
    · rw [← hE.1]
      exact t.1.property
    · rw [← hE.2]
      exact t.2.property
