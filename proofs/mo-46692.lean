import OMAStatements.S_mo_46692
import Mathlib

/-!
Both functions have derivative the identity at every point (power rule), so the
first derivatives are x and y and the second derivatives are deriv id = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have h1 : ∀ c z : ℝ, HasDerivAt (fun t : ℝ => (t^2+c^2)/2) z z := by
    intro c z
    exact (((hasDerivAt_pow 2 z).add_const (c^2)).div_const 2).congr_deriv (by norm_num)
  have h2 : ∀ c z : ℝ, HasDerivAt (fun t : ℝ => (c^2+t^2)/2) z z := by
    intro c z
    exact (((hasDerivAt_pow 2 z).const_add (c^2)).div_const 2).congr_deriv (by norm_num)
  have e1 : deriv (fun t : ℝ => (t^2+y^2)/2) = fun z => z := funext fun z => (h1 y z).deriv
  have e2 : deriv (fun t : ℝ => (x^2+t^2)/2) = fun z => z := funext fun z => (h2 x z).deriv
  refine ⟨(h1 y x).deriv, (h2 x y).deriv, ?_, ?_⟩
  · rw [e1, deriv_id'']
  · rw [e2, deriv_id'']
