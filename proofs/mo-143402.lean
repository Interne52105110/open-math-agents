import OMAStatements.S_mo_143402
import Mathlib

/-!
Apply the operator norm bound and its minimality, identifying the real norm
with absolute value.
-/

theorem OMA.solution : type_of% @OMA.S_mo_143402.main := by
  intro V _ _ f
  constructor
  · intro v
    exact (Real.norm_eq_abs _).symm.le.trans (f.le_opNorm v)
  · intro C hC h
    exact f.opNorm_le_bound hC fun v => (Real.norm_eq_abs _).le.trans (h v)
