import OMAStatements.S_mo_356682
import Mathlib

/-!
Let `P = ∏_{t ∈ T} (X - exp t)`, monic of degree `m = |T|` with coefficients `c_j`. With rates
`1, ..., m+1`, take `b (j+1) = |c_j| + 1`, `a (j+1) = |c_j| + 1 + c_j` for `j < m`, and
`a (m+1) = 1`. The difference of the two sums at `t` is `exp t * P (exp t)`: it vanishes on `T`
and is positive at `max T + 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356682.main := by
  intro T hT
  classical
  let m := T.card
  let P : Polynomial ℝ := ∏ t ∈ T, (Polynomial.X - Polynomial.C (Real.exp t))
  have hPm : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)
  have hPd : P.natDegree = m := by
    simp only [P, m]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)]
    simp
  have hcm : P.coeff m = 1 := by
    rw [← hPd]
    exact hPm.coeff_natDegree
  let f : ℕ → ℝ := fun j => ((j + 1 : ℕ) : ℝ)
  have hf : ∀ j, f j = (j : ℝ) + 1 := by
    intro j
    simp [f]
  have hfl : ∀ j, ⌊f j⌋₊ - 1 = j := by
    intro j
    show ⌊((j + 1 : ℕ) : ℝ)⌋₊ - 1 = j
    rw [Nat.floor_natCast]
    omega
  have hinj : ∀ s : Finset ℕ, Set.InjOn f s := by
    intro s x _ y _ hxy
    rw [hf, hf] at hxy
    exact_mod_cast add_right_cancel hxy
  let A := (Finset.range (m + 1)).image f
  let B := (Finset.range m).image f
  let a : ℝ → ℝ := fun r =>
    if r = (m : ℝ) + 1 then 1 else |P.coeff (⌊r⌋₊ - 1)| + 1 + P.coeff (⌊r⌋₊ - 1)
  let b : ℝ → ℝ := fun r => |P.coeff (⌊r⌋₊ - 1)| + 1
  have key : ∀ t : ℝ, ∑ k ∈ A, a k * Real.exp (k * t) - ∑ k ∈ B, b k * Real.exp (k * t)
      = Real.exp t * P.eval (Real.exp t) := by
    intro t
    have hexp : ∀ j, Real.exp (f j * t) = Real.exp t * Real.exp t ^ j := by
      intro j
      simp only [f]
      rw [Real.exp_nat_mul]
      ring
    have h1 : ∀ j ∈ Finset.range m, a (f j) * Real.exp (f j * t) - b (f j) * Real.exp (f j * t)
        = Real.exp t * (P.coeff j * Real.exp t ^ j) := by
      intro j hj
      have hj' : f j ≠ (m : ℝ) + 1 := by
        rw [hf]
        have : j < m := Finset.mem_range.mp hj
        intro h
        have : (j : ℝ) = m := by linarith
        have : j = m := by exact_mod_cast this
        omega
      simp only [a, b, if_neg hj', hfl, hexp]
      ring
    have h2 : a (f m) * Real.exp (f m * t) = Real.exp t * (P.coeff m * Real.exp t ^ m) := by
      have : f m = (m : ℝ) + 1 := hf m
      simp only [a, if_pos this, hexp, hcm]
      ring
    rw [Finset.sum_image (hinj _), Finset.sum_image (hinj _), Finset.sum_range_succ,
      Polynomial.eval_eq_sum_range, hPd, Finset.sum_range_succ, add_sub_right_comm,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl h1, h2, mul_add, Finset.mul_sum]
  refine ⟨A, B, a, b, (m : ℝ) + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨f 0, Finset.mem_image_of_mem f (by simp)⟩
  · obtain ⟨t, ht⟩ := hT
    have : 0 < m := Finset.card_pos.mpr ⟨t, ht⟩
    exact ⟨f 0, Finset.mem_image_of_mem f (by simpa using this)⟩
  · intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    refine ⟨by rw [hf]; positivity, ?_⟩
    simp only [a]
    split_ifs
    · exact one_pos
    · have := neg_abs_le (P.coeff (⌊f j⌋₊ - 1))
      linarith
  · intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    refine ⟨by rw [hf]; positivity, ?_⟩
    simp only [b]
    positivity
  · exact Finset.card_image_le.trans (Finset.card_range _).le
  · exact (Finset.card_image_le.trans (Finset.card_range _).le).trans (Nat.le_succ _)
  · exact Finset.mem_image.mpr ⟨m, by simp, hf m⟩
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have : j < m + 1 := Finset.mem_range.mp hj
    have : (j : ℝ) ≤ m := by exact_mod_cast (by omega : j ≤ m)
    rw [hf]
    linarith
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have : j < m := Finset.mem_range.mp hj
    have : (j : ℝ) < m := by exact_mod_cast this
    rw [hf]
    linarith
  · intro t ht
    rw [← sub_eq_zero, key]
    have : P.eval (Real.exp t) = 0 := by
      simp only [P]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero ht (by simp)
    rw [this, mul_zero]
  · refine ⟨T.max' hT + 1, ?_⟩
    rw [← sub_ne_zero, key]
    have : 0 < P.eval (Real.exp (T.max' hT + 1)) := by
      simp only [P]
      rw [Polynomial.eval_prod]
      apply Finset.prod_pos
      intro s hs
      have : s < T.max' hT + 1 := by
        have := T.le_max' s hs
        linarith
      simpa using Real.exp_lt_exp.mpr this
    positivity
