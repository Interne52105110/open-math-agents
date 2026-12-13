import OMAStatements.S_mo_70283
import Mathlib

/-!
Expand both quotient derivatives and clear the nonzero denominators.
-/

open OMA.S_mo_70283 in
theorem OMA.solution : type_of% @OMA.S_mo_70283.main := by
  intro K _ D t f ht hf hd
  have hg : G1 D t ≠ 0 := div_ne_zero hd ht
  unfold Dt p1 p2 G2
  rw [D.leibniz_div, D.leibniz_div (D f) f]
  simp only [smul_eq_mul]
  field_simp
  ring