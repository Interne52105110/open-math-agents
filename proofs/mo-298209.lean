import OMAStatements.S_mo_298209
import Mathlib

/-!
The concavity gap of F x = x(t - x/2) is an explicit quadratic identity, closed by ring;
its positivity follows from w > 0, 1 - w > 0 and (a - b)^2 > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab F
  have h1 : F (w*a+(1-w)*b) - (w*F a + (1-w)*F b) = w*(1-w)*(a-b)^2/2 := by
    simp only [F]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have h2 : 0 < 1 - w := by linarith
  have h3 : 0 < (a-b)^2 := by
    have : a - b ≠ 0 := sub_ne_zero.mpr hab
    positivity
  positivity
