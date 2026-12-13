import OMAStatements.S_mo_307567
import Mathlib

/-!
The lower bound and the bound at the origin force a positive sum of slopes.
Adding the two remaining upper bounds now contradicts the small size of ε.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hsmall hc h₁ h₂ h₃
  have hs : 0 < a + b := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hε.le]
  linarith [mul_le_mul_of_nonneg_left hsmall hs.le]
