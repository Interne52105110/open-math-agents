import OMAStatements.S_mo_335960

/-!
Induction on `n`, for all `x ≥ 2` at once. The inner argument `y = n + 4 - (n + 2) / x` satisfies
`y ≥ 2`, and with `y - 1 = ((n + 3) x - (n + 2)) / x` and
`(n + 1) (y - 1) + 1 = (n + 2) ((n + 2) x - (n + 1)) / x` the induction hypothesis gives the
claimed value after adding `1 / (n + 2)!`.
-/

open OMA.S_mo_335960

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    show 3 - 1 / x = partialSum (0 + 1)
      + 1 / ((0 + 1).factorial : ℝ) * (x - 1) / (((0 + 1 : ℕ) : ℝ) * x + 1 - ((0 + 1 : ℕ) : ℝ))
    have hS : partialSum (0 + 1) = 2 := by
      unfold partialSum
      norm_num [Finset.sum_range_succ]
    rw [hS]
    norm_num
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have hx0 : 0 < x := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hq : ((n : ℝ) + 2) / x ≤ ((n : ℝ) + 2) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hx
    have hy : 2 ≤ (n : ℝ) + 4 - ((n : ℝ) + 2) / x := by linarith
    have hstep : fraction (n + 1) x = fraction n ((n : ℝ) + 4 - ((n : ℝ) + 2) / x) := rfl
    rw [hstep, ih _ hy]
    have hS : partialSum (n + 1 + 1) = partialSum (n + 1) + 1 / ((n + 1 + 1).factorial : ℝ) := by
      unfold partialSum
      rw [Finset.sum_range_succ]
    have hf : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfpos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hS, hf, add_assoc]
    congr 1
    have d1 : (0 : ℝ) < ((n : ℝ) + 2) * x - ((n : ℝ) + 1) := by nlinarith
    have e1 : (((n + 1 : ℕ) : ℝ)) * ((n : ℝ) + 4 - ((n : ℝ) + 2) / x) + 1 - ((n + 1 : ℕ) : ℝ)
        = ((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1)) / x := by
      push_cast
      field_simp
      ring
    have e2 : (n : ℝ) + 4 - ((n : ℝ) + 2) / x - 1
        = (((n : ℝ) + 2) * x - ((n : ℝ) + 1) + (x - 1)) / x := by
      field_simp
      ring
    have e3 : (((n + 1 + 1 : ℕ) : ℝ)) * x + 1 - ((n + 1 + 1 : ℕ) : ℝ)
        = ((n : ℝ) + 2) * x - ((n : ℝ) + 1) := by
      push_cast
      ring
    rw [mul_div_assoc, mul_div_assoc, e1, e2, e3]
    generalize ((n : ℝ) + 2) * x - ((n : ℝ) + 1) = D at d1
    have hD : D ≠ 0 := d1.ne'
    have hn2 : (n : ℝ) + 2 ≠ 0 := by linarith
    field_simp
