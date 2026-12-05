import OMAStatements.S_mo_330466
import Mathlib

/-!
Forward: for distinct selected vertices in the same block, adjacency holds because blocks are
cliques; in different blocks, the hypothesis forbids adjacency. Backward: vertices of different
blocks are distinct by disjointness, so the equivalence forces non-adjacency.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330466.main := by
  intro V I G C hd hc
  constructor
  · intro h i j u v hu hv huv
    by_cases hij : i = j
    · subst hij
      exact iff_of_true (hc i hu hv huv) rfl
    · exact iff_of_false (h i j hij u hu v hv) hij
  · intro h i j hij u hu v hv hadj
    have huv : u ≠ v := by
      rintro rfl
      exact Set.disjoint_left.mp (hd hij) hu hv
    exact hij ((h i j u v hu hv huv).mp hadj)
