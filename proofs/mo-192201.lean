import OMAStatements.S_mo_192201
import Mathlib

/-!
The coefficient `newtonCoeff f n` is the `n`-th forward difference of `f` at `0`, so Newton's
forward formula gives `f k = ∑ n, k.choose n * c n`, and `c n = 0` beyond the degree.
`binomPoly n` evaluates to `m.choose n` at naturals. Summing over `k ≤ m` with the hockey stick
identity and `(m + 1).choose (n + 1) = (m + 1) / (n + 1) * m.choose n` gives the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_192201.main := by
  intro f m
  set c : ℕ → ℚ := fun n => OMA.S_mo_192201.newtonCoeff f n with hcdef
  have hc : ∀ n, c n = (fwdDiff (1 : ℚ))^[n] f.eval 0 := by
    intro n
    rw [fwdDiff_iter_eq_sum_shift]
    simp only [hcdef, OMA.S_mo_192201.newtonCoeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have ha : ∀ k : ℕ, f.eval (k : ℚ) = ∑ n ∈ Finset.range (k + 1), (k.choose n : ℚ) * c n := by
    intro k
    have h := shift_eq_sum_fwdDiff_iter (1 : ℚ) f.eval k 0
    rw [zero_add, nsmul_eq_mul, mul_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hc, nsmul_eq_mul]
  have hb : ∀ n, f.natDegree < n → c n = 0 := by
    intro n hn
    rw [hc, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hn]
    rfl
  have F1 : ∀ n : ℕ, (OMA.S_mo_192201.binomPoly n).eval (m : ℚ) = (m.choose n : ℚ) := by
    intro n
    rw [OMA.S_mo_192201.binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range, div_eq_inv_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have Hn : ∀ M n : ℕ, ∑ k ∈ Finset.range (M + 1), k.choose n = (M + 1).choose (n + 1) := by
    intro M n
    induction M with
    | zero => rw [Finset.sum_range_one, Nat.choose_succ_succ', Nat.choose_zero_succ, add_zero]
    | succ M ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (M + 1) n, add_comm]
  have R : ∀ n : ℕ, ((m + 1).choose (n + 1) : ℚ) = ((m : ℚ) + 1) / ((n : ℚ) + 1) * (m.choose n : ℚ) := by
    intro n
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    exact_mod_cast (Nat.add_one_mul_choose_eq m n).symm
  set K := f.natDegree + m with hK
  have hL : (OMA.S_mo_192201.newtonDivide f).eval (m : ℚ)
      = ∑ n ∈ Finset.range (K + 1), c n / ((n : ℚ) + 1) * (m.choose n : ℚ) := by
    rw [OMA.S_mo_192201.newtonDivide, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, F1]
    push_cast
    apply Finset.sum_subset
    · exact Finset.range_subset_range.mpr (by omega)
    · intro n _ hn
      rw [Finset.mem_range, not_lt] at hn
      rw [show OMA.S_mo_192201.newtonCoeff f n = 0 from hb n (by omega), zero_div, zero_mul]
  have hR : ∑ k ∈ Finset.range (m + 1), f.eval (k : ℚ)
      = ∑ n ∈ Finset.range (K + 1), ((m + 1).choose (n + 1) : ℚ) * c n := by
    have e1 : ∀ k ∈ Finset.range (m + 1), f.eval (k : ℚ)
        = ∑ n ∈ Finset.range (K + 1), (k.choose n : ℚ) * c n := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ha k]
      apply Finset.sum_subset
      · exact Finset.range_subset_range.mpr (by omega)
      · intro n _ hn
        rw [Finset.mem_range, not_lt] at hn
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_mul, ← Hn m n]
    push_cast
    rfl
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hm : (m : ℚ) + 1 ≠ 0 := by positivity
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [R]
  push_cast
  field_simp
