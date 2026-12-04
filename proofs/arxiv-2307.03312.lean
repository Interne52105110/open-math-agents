import OMAStatements.S_arxiv_2307_03312
import Mathlib

/-!
The determinant of a two by two matrix is `A 0 0 * A 1 1 - A 0 1 * A 1 0`; after writing the four
entries explicitly the claim is a polynomial identity.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03312.main := by
  intro R _ b11 b12 b13 b22 b23 b33 p0 p1 p2
  rw [Matrix.det_fin_two]
  show (b11 * p1 ^ 2 + 2 * b13 * p1 * p2 + b33 * p2 ^ 2 - p0 ^ 2 * 1)
      * (b33 * p1 ^ 2 + 2 * b23 * p1 * p2 + b22 * p2 ^ 2 - p0 ^ 2 * 1)
      - (b13 * p1 ^ 2 + (b33 + b12) * p1 * p2 + b23 * p2 ^ 2 - p0 ^ 2 * 0)
      * (b13 * p1 ^ 2 + (b33 + b12) * p1 * p2 + b23 * p2 ^ 2 - p0 ^ 2 * 0) = _
  ring
