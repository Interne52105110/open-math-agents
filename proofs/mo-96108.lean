import OMAStatements.S_mo_96108
import Mathlib

/-!
A principal ultrafilter on the naturals admits no strictly finer ultrafilter.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96108.main) := by
  intro h
  obtain ⟨U, hU, hn⟩ := h ℕ (pure 0) inferInstance
  have he : U = pure 0 := Ultrafilter.eq_of_le hU
  exact hn 0 (by rw [he, Ultrafilter.coe_pure])
