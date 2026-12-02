import OMAStatements.S_mo_441480
import Mathlib

/-!
This is Dirichlet's unit theorem in rank form. Mathlib proves it as
`NumberField.Units.finrank_eq`: the unit group modulo its finite torsion subgroup is isomorphic
to the unit lattice in the logarithmic space, a full lattice of rank `card (InfinitePlace K) - 1`,
and quotienting by torsion does not change the rank over the integers. The right-hand side
`NumberField.Units.rank K` unfolds by definition to the number in the statement.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441480.main := by
  intro K _ _
  exact NumberField.Units.finrank_eq K
