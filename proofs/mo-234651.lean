import OMAStatements.S_mo_234651
import Mathlib

/-!
Both the numerator and the denominator of the left side are k^4 times those of the right side,
since the quartic is homogeneous of degree 4 and the determinant scales by k^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk _
  have h1 : OMA.S_mo_234651.quartic a b c d e (x*(k*p)+y*(k*r)) (x*(k*q)+y*(k*s)) =
      k^4 * OMA.S_mo_234651.quartic a b c d e (x*p+y*r) (x*q+y*s) := by
    unfold OMA.S_mo_234651.quartic
    ring
  have h2 : ((k*p)*(k*s)-(k*q)*(k*r))^2 = k^4 * (p*s-q*r)^2 := by ring
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 4 hk)]
