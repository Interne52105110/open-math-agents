import OMAStatements.S_mo_333515
import Mathlib

/-!
The case `n = 0` gives the converse. For the direct implication, each iterate of a ring
automorphism is obtained by applying the automorphism again, and ring automorphisms preserve
irreducibility (`MulEquiv.irreducible_iff`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  constructor
  · intro hx n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (MulEquiv.irreducible_iff φ).2 ih
  · intro h
    exact h 0
