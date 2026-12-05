import OMAStatements.S_mo_220490
import Mathlib

/-!
Expanding with the idempotence of P and Q gives (P+Q)*(P+Q) = (P+Q) + (P*Q + Q*P),
which equals P+Q exactly when P*Q + Q*P = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have e : (P + Q) * (P + Q) = P + Q + (P * Q + Q * P) := by
    rw [add_mul, mul_add, mul_add, hP, hQ]
    abel
  rw [e]
  exact add_eq_left
