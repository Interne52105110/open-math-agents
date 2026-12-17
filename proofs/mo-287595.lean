import OMAStatements.S_mo_287595
import Mathlib

/-!
The value on the universal variable is a polynomial unit, hence constant.
Naturality identifies its evaluations at zero and at any algebra element.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_287595.main := by
  intro K _ E hzero hnat A _ _ a
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (E K[X] X).isUnit
  have he (b : A) := hnat K[X] A (aeval b) X
  have hc (b : A) : algebraMap K A r = (E A b : A) := by
    simpa only [← hr, aeval_C, aeval_X] using he b
  apply Units.ext
  rw [← hc a, hc 0, hzero]
