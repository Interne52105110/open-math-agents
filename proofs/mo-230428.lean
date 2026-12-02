import OMAStatements.S_mo_230428
import Mathlib

/-!
All four claims are about explicit finite multisets of natural numbers, so they are decided by
evaluating both sides: the six products 3*2, 3*5, 3*5, 4*2, 4*5, 4*5 are 6, 15, 15, 8, 20, 20.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230428.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
