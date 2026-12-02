import OMAStatements.S_arxiv_1910_12161
import Mathlib

/-!
Every complex polynomial splits, and for a split polynomial the logarithmic derivative at a
point that is not a root is the sum of `1 / (z - w)` over the roots `w`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12161.main := by
  intro p z hz
  exact (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hz
