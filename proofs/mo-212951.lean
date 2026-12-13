import OMAStatements.S_mo_212951
import Mathlib

/-!
A zero morphism from one to zero would reverse the strict order.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_212951.main := by
  constructor
  intro h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (0 : (1 : Fin 2) ⟶ 0))
