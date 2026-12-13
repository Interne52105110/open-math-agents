import OMAStatements.S_mo_137291
import Mathlib

/-!
Multiply Kronecker factors separately. Orthogonal idempotents eliminate the cross terms.
-/

open OMA.S_mo_137291 in
open Matrix in
open scoped Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_137291.main := by
  intro R _ m k
  have unit (P : Matrix (Fin m) (Fin m) R) :
      kTheoryProd P (1 : Matrix (Fin k) (Fin k) R) = 1 := by
    rw [kTheoryProd, ← add_kronecker, show P + (1 - P) = 1 by abel, one_kronecker_one]
  have prod (P : Matrix (Fin m) (Fin m) R) (L T : Matrix (Fin k) (Fin k) R)
      (h : P * P = P) : kTheoryProd P L * kTheoryProd P T = kTheoryProd P (L * T) := by
    have e : (1 - P) * (1 - P) = 1 - P := by
      rw [mul_sub, mul_one, sub_mul, one_mul, h, sub_self, sub_zero]
    simp only [kTheoryProd, add_mul, mul_add, ← mul_kronecker_mul, e, h,
      show P * (1-P) = 0 by rw [mul_sub, mul_one, h, sub_self],
      show (1-P) * P = 0 by rw [sub_mul, one_mul, h, sub_self],
      zero_kronecker, add_zero, zero_add, one_mul]
  refine ⟨fun P L T h => ⟨unit P, prod P L T h⟩, ?_, ?_, ?_⟩
  · intro P L T h a b
    rw [prod P L T h, prod P T L h, a, b]
    exact ⟨unit P, unit P⟩
  · intro P Q L _ _ h _
    constructor
    · simp [kTheoryProd]
    · have e : (1-P) * (1-Q) = 1-(P+Q) := by
        rw [mul_sub, mul_one, sub_mul, one_mul, h, sub_zero, sub_sub]
      simp only [kTheoryProd, add_mul, mul_add, ← mul_kronecker_mul, e, h,
        show P * (1-Q) = P by rw [mul_sub, mul_one, h, sub_zero],
        show (1-P) * Q = Q by rw [sub_mul, one_mul, h, sub_zero],
        zero_kronecker, zero_add, one_mul, mul_one, add_kronecker, add_assoc]
      ac_rfl
  · intro P U T L V W hu hv
    simp only [kTheoryProd, mul_add, add_mul, ← mul_kronecker_mul, mul_one,
      mul_sub, sub_mul, hu, hv]
