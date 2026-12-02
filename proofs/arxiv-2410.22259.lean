import OMAStatements.S_arxiv_2410_22259
import Mathlib

/-!
Finite computations in `ZMod 20`. For `(i, j) = (1, 0)` the class is `(4, 8)`: the first
reflection sends it to `(16, 12) ≠ (4, 8)` and the second fixes it, while `-(4, 8) = (16, 12)`.
For `(i, j) = (0, 1)` the class is `(5, 5)`: the first reflection fixes it and the second sends
it to `(15, 15) = -(5, 5)`. The last identity is checked on all four hundred pairs.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22259.main := by
  refine ⟨⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩, by decide⟩
