import OMAStatements.S_mo_454616
import Mathlib

/-!
Choose the unique possible preimage for each multiple and lattice index.
A point outside this array yields a nontorsion class.
-/

open OMA.S_mo_454616 in
theorem OMA.solution : type_of% @OMA.S_mo_454616.main := by
  intro K V B D C A p lattice mul pow unit exp cexp includeD flat forget compare big sur inj hp ker hc hf tors
  classical
  obtain ⟨v₀, _⟩ := big (fun _ => lattice)
  have aux : ∀ n j, ∃ w, ∀ v, mul n v = lattice j → v = w := by
    intro n j
    by_cases h : ∃ v, mul n v = lattice j
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun v hv => inj n v w (hv.trans hw.symm)⟩
    exact ⟨v₀, fun v hv => (h ⟨v, hv⟩).elim⟩
  choose e he using aux
  obtain ⟨v, hv⟩ := big e
  obtain ⟨k, rfl⟩ := sur v
  have hn : ∀ n, pow n (forget (flat (cexp k))) ≠ unit := by
    intro n h
    rw [hf, hc, hp] at h
    obtain ⟨j, hj⟩ := ker _ h
    exact hv n j (he n j _ hj)
  refine ⟨cexp k, hn, ?_⟩
  intro a ha
  obtain ⟨n, h⟩ := tors a
  exact hn n (ha ▸ h)
