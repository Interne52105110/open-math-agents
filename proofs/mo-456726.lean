import OMAStatements.S_mo_456726
import Mathlib

/-!
Both forbidden configurations force eight units of deficit on a list of rank at most seven.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456726.main := by
  intro A X add van jet N r t u cancel h0 h5 h1 heq hlo hhi hv hj
  have bad (L : List A) (hr : r L ≤ 7) (hu : ∀ i, u L i + 2 ≤ N) : False := by
    have := hlo L
    have := hhi L
    have := hu 0
    have := hu 1
    have := hu 2
    have := hu 3
    omega
  constructor
  · intro x x' y y' hx hx' hy hy' e
    by_cases h : y = y'
    · subst y'
      exact ⟨cancel _ _ _ e, rfl⟩
    apply False.elim
    apply bad [y', y, x, x']
    · exact (heq _ _ _ _ e).trans (by
        have := h5 y [x,x']
        have := h1 x [x'] hx
        have := h1 x' [] hx'
        omega)
    · intro i
      exact hv _ i y y' (by simp) (by simp) h (hy i) (hy' i)
  · intro x y hx hy h
    apply bad [x,y]
    · have := h1 x [y] hx
      have := h5 y []
      omega
    · intro i
      exact hj _ i x y (by simp) (by simp) hx (hy i) (h i)
