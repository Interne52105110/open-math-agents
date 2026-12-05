import OMAStatements.S_mo_153154
import Mathlib

/-!
Write s = sqrt n, so that sqrt (n^3) = n * s and n = s^2. The hypothesis becomes
s^4/2 <= C * s^3, hence s/2 <= C, and squaring gives n = s^2 <= 4 C^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have h3 : Real.sqrt (n ^ 3) = n * Real.sqrt n := by
    rw [show n ^ 3 = n ^ 2 * n by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
  rw [h3] at h
  have e1 : Real.sqrt n ^ 4 = n ^ 2 := by
    rw [show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 by ring, hsq]
  have e2 : Real.sqrt n ^ 3 = n * Real.sqrt n := by
    rw [show Real.sqrt n ^ 3 = Real.sqrt n ^ 2 * Real.sqrt n by ring, hsq]
  have h' : Real.sqrt n ^ 4 / 2 ≤ C * Real.sqrt n ^ 3 := by
    rw [e1, e2]
    exact h
  have hs3 : 0 < Real.sqrt n ^ 3 := by positivity
  have h1 : Real.sqrt n / 2 ≤ C := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_lt_mul_of_pos_right hc hs3]
  rw [← hsq]
  nlinarith [mul_nonneg hs.le hC]
