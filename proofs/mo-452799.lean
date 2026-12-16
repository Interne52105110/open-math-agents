import OMAStatements.S_mo_452799
import Mathlib

/-!
Insert vertex 4 across face 013. Three forward flips and one reverse flip
isolate vertex 2 in a removable pair. Check each gluing directly.
-/

open OMA.S_mo_452799 in
theorem OMA.solution : type_of% @OMA.S_mo_452799.main := by
  let s0 : Configuration :=
    [(0, [(0, 1), (1, 1), (2, 2), (3, 1)]),
      (1, [(0, 0), (1, 0), (2, 5), (3, 0)]),
      (2, [(0, 5), (1, 5), (3, 5), (4, 0)]),
      (5, [(0, 2), (1, 2), (3, 2), (4, 1)])]
  let s1 : Configuration :=
    [(1, [(0, 3), (1, 4), (2, 5), (3, 6)]),
      (5, [(0, 3), (1, 4), (3, 6), (4, 1)]),
      (3, [(1, 4), (2, 5), (3, 6), (4, 1)]),
      (4, [(0, 3), (2, 5), (3, 6), (4, 1)]),
      (6, [(0, 3), (1, 4), (2, 5), (4, 1)])]
  let s2 : Configuration :=
    [(5, [(0, 8), (1, 4), (3, 6), (4, 8)]),
      (4, [(0, 10), (2, 5), (3, 6), (4, 10)]),
      (6, [(0, 7), (1, 4), (2, 5), (4, 7)]),
      (10, [(0, 4), (2, 8), (3, 7), (4, 4)]),
      (8, [(0, 5), (1, 10), (3, 7), (4, 5)]),
      (7, [(0, 6), (1, 10), (2, 8), (4, 6)])]
  let s3 : Configuration :=
    [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]),
      (10, [(0, 12), (2, 8), (3, 7), (4, 14)]),
      (8, [(0, 5), (1, 10), (3, 7), (4, 5)]),
      (7, [(0, 12), (1, 10), (2, 8), (4, 14)]),
      (12, [(1, 10), (2, 11), (3, 7), (4, 14)]),
      (11, [(0, 12), (1, 5), (3, 5), (4, 14)]),
      (14, [(0, 12), (1, 10), (2, 11), (3, 7)])]
  let s4 : Configuration :=
    [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]),
      (8, [(0, 5), (1, 13), (3, 7), (4, 5)]),
      (7, [(0, 9), (1, 9), (2, 8), (4, 9)]),
      (11, [(0, 13), (1, 5), (3, 5), (4, 13)]),
      (13, [(0, 11), (1, 8), (3, 9), (4, 11)]),
      (9, [(0, 7), (1, 7), (2, 13), (4, 7)])]
  have h0 : Move initial s0 :=
    @Move.insert initial s0 0 1 3 4 0 1 2 5 (by decide +kernel)
  have h1 : Move s0 s1 :=
    @Move.flip s0 s1 0 1 3 4 2 2 0 6 4 3 (by decide +kernel)
  have h2 : Move s1 s2 :=
    @Move.flip s1 s2 1 2 3 4 0 3 1 7 8 10 (by decide +kernel)
  have h3 : Move s2 s3 :=
    @Move.flip s2 s3 0 2 4 1 3 6 4 14 11 12 (by decide +kernel)
  have h4 : Move s3 s4 :=
    @Move.unflip s4 s3 1 0 4 2 3 9 13 14 12 10 (by decide +kernel)
  have h5 : Move s4 target :=
    @Move.remove target s4 0 1 4 2 8 13 7 9 (by decide +kernel)
  exact (((((Relation.ReflTransGen.single h0).tail h1).tail h2).tail h3).tail h4).tail h5
