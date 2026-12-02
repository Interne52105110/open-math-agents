import OMAStatements.S_mo_99679
import Mathlib

/-!
This is faithfully flat descent of finite generation, which is in Mathlib: finitely many
generators of the base change involve finitely many elements of M, and the submodule they span
becomes everything after base change, hence is everything by faithful flatness. The Noetherian
hypothesis is not needed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_99679.main := by
  intro R S M _ _ _ _ _ _ _ _
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
