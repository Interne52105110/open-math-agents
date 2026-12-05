import OMAStatements.S_mo_334058
import Mathlib

/-!
The derivative of a constant is zero, twice. A constant function is in L^2 of the real line
iff it is zero or the measure is finite; the zero function qualifies, while the constant 1
does not since the Lebesgue measure of the real line is infinite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by
  refine ⟨fun x => by simp,
    (MeasureTheory.memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).2 (Or.inl rfl), ?_⟩
  rw [MeasureTheory.memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top]
  simp
