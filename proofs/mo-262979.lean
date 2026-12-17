import OMAStatements.S_mo_262979
import Mathlib

/-!
Subtract lifts to obtain a kernel element.
Exactness identifies the obstruction, and injectivity recovers the original class.
-/

open OMA.S_mo_262979 in
theorem OMA.solution : type_of% @OMA.S_mo_262979.main := by
  intro G L P Q G' L' P' _ _ _ _ _ _ _ r d e r' d' D D₀ D₁ hr hd hr' inj h₀ h₁
  constructor
  · intro a l hl
    refine ⟨(hd _).mpr ⟨l, rfl⟩, ?_, ?_, ?_⟩
    · rw [h₁, hl]
      exact (hr' _).mpr ⟨a, rfl⟩
    · intro m hm
      exact ⟨l-m, by rw [map_sub, hl, hm, sub_self], map_sub _ _ _⟩
    · constructor
      · rintro ⟨b, hb, he⟩
        obtain ⟨s, hs⟩ := (hr (l-b)).mp (by rw [map_sub, he, sub_self])
        exact ⟨s, inj (by rw [← h₀, hs, map_sub, hl, hb, sub_zero])⟩
      · rintro ⟨s, rfl⟩
        refine ⟨l-r s, by rw [map_sub, h₀, hl, sub_self], ?_⟩
        rw [map_sub, (hr _).mpr ⟨s, rfl⟩, sub_zero]
  · intro p hp h
    obtain ⟨l, rfl⟩ := (hd _).mp hp
    rw [h₁] at h
    obtain ⟨a, ha⟩ := (hr' _).mp h
    exact ⟨a, l, ha.symm, rfl⟩
