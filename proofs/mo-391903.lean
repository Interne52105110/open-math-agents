import OMAStatements.S_mo_391903
import Mathlib

/-!
Expand the Jordan products and cancel equal words in the associative ring.
-/

open OMA.S_mo_391903 in
theorem OMA.solution : type_of% @OMA.S_mo_391903.main := by
  intro A _ x y
  constructor
  · intro z
    unfold commLeftJMul leftJMul jMul
    noncomm_ring
  · intro u v
    unfold commLeftJMul leftJMul jMul
    noncomm_ring
