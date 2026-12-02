import OMAStatements.S_mo_463724
import Mathlib

/-!
An Archimedean ordered field embeds into the reals by sending each element to the supremum of
the rationals below it. Mathlib packages this map as
`ConditionallyCompleteLinearOrderedField.inducedOrderRingHom`, and records the resulting
existence statement as `Real.nonemptyOrderRingHom`, which is exactly the claim.
The proof term is ascribed the statement wrapped in `id`: this changes nothing mathematically and
only keeps the overlapping-instances linter, which objects to the instance binders of the
statement itself, from printing a warning for this declaration.
-/

theorem OMA.solution : type_of% @OMA.S_mo_463724.main :=
  (by
    intro K _ _ _ _
    exact Real.nonemptyOrderRingHom K : id (type_of% @OMA.S_mo_463724.main))
