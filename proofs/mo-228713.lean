import OMAStatements.S_mo_228713
import Mathlib

/-!
In ZMod 5, doubling cycles 1 to 2 to 4 to 3. Applying the invariance at 1, 2 and 4 gives
f 2 = f 1, f 4 = f 2 and f 3 = f 4, so f is constant on the nonzero elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f h x hx
  have e1 : (2 : ZMod 5) * 1 = 2 := by decide
  have e2 : (2 : ZMod 5) * 2 = 4 := by decide
  have e3 : (2 : ZMod 5) * 4 = 3 := by decide
  have h2 := h 1
  rw [e1] at h2
  have h4 := h 2
  rw [e2, h2] at h4
  have h3 := h 4
  rw [e3, h4] at h3
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h2
  · exact h3
  · exact h4
