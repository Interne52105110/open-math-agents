import OMAStatements.S_mo_212259
import Mathlib

/-!
The quotient identity follows from x^2 - y^2 = (x - y)(x + y), and the integrand is the
constant 1, whose integral over [0,1] is 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · rw [div_eq_iff (sub_ne_zero.2 hxy)]
    ring
  · simp
