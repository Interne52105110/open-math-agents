import OMAStatements.S_arxiv_2405_19090
import Mathlib

/-!
Substitute the given values of `b` and of the dimension, clear the denominator `k + h`, and the
claim becomes a polynomial identity (completing the square in `s`).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19090.main := by
  intro k h s a b dimHalf eps hK hd hb
  unfold OMA.S_arxiv_2405_19090.conformalWeight OMA.S_arxiv_2405_19090.unitarityThreshold
  rw [hb, hd]
  field_simp
  ring
