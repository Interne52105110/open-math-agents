import OMAStatements.S_mo_65118

/-!
The `(u, v)` entry of the `n`-th power of the adjacency matrix is the number of walks of length `n`
from `u` to `v`, i.e. the cardinality of `G.finsetWalkLength n u v`. Splitting this finite set
according to whether the walk is a path gives the first claim, and the second claim is the
description of the first part of the splitting as a subtype.
-/

open OMA.S_mo_65118

theorem OMA.solution : type_of% @OMA.S_mo_65118.main := by
  intro V _ _ G _ n u v
  constructor
  · rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, SimpleGraph.card_set_walk_length_eq,
      simplePathCount, repeatedWalkCount, Finset.card_filter_add_card_filter_not]
    rfl
  · rw [simplePathCount]
    refine (Fintype.card_of_subtype _ fun w => ?_).symm
    rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff, and_comm]
