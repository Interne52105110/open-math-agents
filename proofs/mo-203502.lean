import OMAStatements.S_mo_203502

/-!
The statement is false for `p = 2`: `2 ^ 2 - 1 = 3 = 3 * 1 ^ 2` with `3` squarefree, but
`π * 2 / log 2 > 6` (because `π > 3` and `log 2 < 0.7`), so `(π * 2 / log 2) ^ 2 > 36 > 3`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203502.main) := by
  intro h
  have h1 := h 2 Nat.prime_two 3 1 (by norm_num) Nat.prime_three.squarefree
  push_cast at h1
  have hl : Real.log 2 < 0.7 := by
    have h2 := Real.log_two_lt_d9
    linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := Real.pi_gt_three
  have h6 : 6 ≤ Real.pi * 2 / Real.log 2 := by
    rw [le_div_iff₀ hl0]
    nlinarith
  nlinarith
