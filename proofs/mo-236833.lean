import OMAStatements.S_mo_236833
import Mathlib

/-!
Induction on n: p (y+z)^(n+1) = (p (y+z)^n)(y+z) = p y^n (y+z) = p y^n y + p y^n z,
and the last term vanishes by hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236833.main := by
  intro R _ p y z h n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_add, h n, add_zero, mul_assoc]
