import OMAStatements.S_oeis_a089574
import Mathlib

/-!
By Pascal's rule each term `C(m + 1, k + 1)` of `P (m + 1)` is `C(m, k) + C(m, k + 1)`, so
`P (m + 1) = P m + a (m + 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a089574.main := by
  intro m
  have e1 : (m + 1).choose 1 = m.choose 0 + m.choose 1 := Nat.choose_succ_succ' m 0
  have e2 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ' m 1
  have e3 : (m + 1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ' m 2
  have e4 : (m + 1).choose 4 = m.choose 3 + m.choose 4 := Nat.choose_succ_succ' m 3
  have e5 : (m + 1).choose 5 = m.choose 4 + m.choose 5 := Nat.choose_succ_succ' m 4
  have e6 : (m + 1).choose 6 = m.choose 5 + m.choose 6 := Nat.choose_succ_succ' m 5
  have h : OMA.S_oeis_a089574.P (m + 1) =
      OMA.S_oeis_a089574.P m + OMA.S_oeis_a089574.a (m + 1) := by
    unfold OMA.S_oeis_a089574.P OMA.S_oeis_a089574.a
    rw [Nat.add_sub_cancel, e1, e2, e3, e4, e5, e6, Nat.choose_zero_right]
    ring
  rw [h]
  omega
