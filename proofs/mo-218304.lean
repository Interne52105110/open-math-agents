import OMAStatements.S_mo_218304
import Mathlib

/-!
Direct application of Mathlib's Hensel lemma for the p-adic integers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218304.main := by
  intro p _ F a h
  obtain ⟨z, hz, hza, -⟩ := hensels_lemma h
  exact ⟨z, hz, hza⟩
