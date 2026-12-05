import OMAStatements.S_mo_187460
import Mathlib

/-!
The first conjunct is a ring identity. For the second, the integral of 1 over [0,L] is L,
so the hypothesis reads L^2/2 ≤ C * L, and dividing by L > 0 gives L/2 ≤ C.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187460.main := by
  intro L C hL
  refine ⟨by ring, fun h => ?_⟩
  simp at h
  nlinarith
