import OMAStatements.S_mo_211839
import Mathlib

/-!
Take u = (0, 1, 0, -c/a) and v = (0, 0, a, b). The minors involving index 0 vanish, the other
three are a, b and c. Independence: coordinate 1 forces s = 0, then coordinate 2 forces t = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha _ _
  refine ⟨![0, 1, 0, -c / a], ![0, 0, a, b], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    have h1 := h 1
    have h2 := h 2
    simp at h1 h2
    exact ⟨h1, h2.resolve_right ha⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [ha]
