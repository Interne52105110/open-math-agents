import OMAStatements.S_mo_93135
import Mathlib

/-!
Apply the degree sum formula to both graphs. Regularity identifies twice the ambient edge count with the vertex count times the degree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_93135.main := by
  intro V _ _ _ Γ A _ _ d hd hreg _
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  have hg : (Fintype.card V : ℝ) * d = 2 * Γ.edgeFinset.card := by
    have h := Γ.sum_degrees_eq_twice_card_edges
    simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    exact_mod_cast h
  have ha : ∑ v, (A.degree v : ℝ) = 2 * A.edgeFinset.card := by
    exact_mod_cast A.sum_degrees_eq_twice_card_edges
  have he : (0 : ℝ) < Γ.edgeFinset.card := by
    linarith [mul_pos hn hd']
  simp only [hreg, ← Finset.sum_div, ha]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * A.edgeFinset.card) hg]
