import OMAStatements.S_mo_385917
import Mathlib

/-!
Direct computation: every monomial of F contains y or l⁴, so F vanishes at the origin, and after the
Leibniz rule every term of each partial derivative still carries a factor vanishing at the origin.
-/

theorem OMA.solution : type_of% @OMA.S_mo_385917.main := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [OMA.S_mo_385917.F]
