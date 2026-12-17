import OMAStatements.S_mo_158130
import Mathlib

/-!
At zero the two spectral parameters coincide.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158130.main) := by
  intro h
  obtain ⟨φ, _, hn⟩ := h 1 0 one_ne_zero rfl
  exact hn (by rw [neg_zero])
