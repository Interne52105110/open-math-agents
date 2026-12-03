import OMAStatements.S_arxiv_2405_04331
import Mathlib

/-!
A traceless Y has the form [[p, q], [r, -p]]. Hiding sqrt 3 behind a variable s with s * s = 3,
the identity becomes four polynomial identities in p, q, r, s, each a multiple of s * s - 3.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y hY
  rw [Matrix.trace_fin_two] at hY
  have hY' : Y = !![Y 0 0, Y 0 1; Y 1 0, -Y 0 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linarith
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [hY']
  generalize Y 0 0 = p
  generalize Y 0 1 = q
  generalize Y 1 0 = r
  simp only [OMA.S_arxiv_2405_04331.rotTwo, OMA.S_arxiv_2405_04331.rotFour]
  generalize Real.sqrt 3 = s at hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_arxiv_2405_04331.J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  · linear_combination (q / 2) * hs
  · linear_combination (-p / 2) * hs
  · linear_combination (-p / 2) * hs
  · linear_combination (-r / 2) * hs
