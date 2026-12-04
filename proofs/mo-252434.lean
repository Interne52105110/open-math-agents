import OMAStatements.S_mo_252434
import Mathlib

/-!
Wielandt's argument. If `a * b - b * a = 1` then by induction
`a * b ^ (n + 1) - b ^ (n + 1) * a = (n + 1) • b ^ n` for every `n`. Taking norms,
`(n + 1) * ‖b ^ n‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖b ^ n‖`, so `b ^ N = 0` as soon as `N > 2 * ‖a‖ * ‖b‖`.
The identity then gives `b ^ n = 0` whenever `b ^ (n + 1) = 0`, and descending to `n = 0` yields
`1 = 0`, which is false in a nontrivial algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_252434.main := by
  intro A _ _ _ _ a b h
  have h1 : a * b - b * a = 1 := sub_eq_zero.mp h
  have key : ∀ n : ℕ, a * b ^ (n + 1) - b ^ (n + 1) * a = ((n : ℂ) + 1) • b ^ n := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      have e : a * b ^ (n + 1 + 1) - b ^ (n + 1 + 1) * a =
          (a * b ^ (n + 1) - b ^ (n + 1) * a) * b + b ^ (n + 1) * (a * b - b * a) := by
        rw [pow_succ b (n + 1)]
        simp only [sub_mul, mul_sub, mul_assoc]
        abel
      rw [e, ih, h1, mul_one, smul_mul_assoc, ← pow_succ, Nat.cast_succ,
        add_smul ((n : ℂ) + 1) 1, one_smul]
  have hb : ∀ n : ℕ, ((n : ℝ) + 1) * ‖b ^ n‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖b ^ n‖ := by
    intro n
    have h2 : ‖((n : ℂ) + 1) • b ^ n‖ = ((n : ℝ) + 1) * ‖b ^ n‖ := by
      have h3 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
      rw [norm_smul, h3]
    rw [← h2, ← key n]
    calc ‖a * b ^ (n + 1) - b ^ (n + 1) * a‖
        ≤ ‖a * b ^ (n + 1)‖ + ‖b ^ (n + 1) * a‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * (‖b‖ * ‖b ^ n‖) + ‖b ^ n‖ * ‖b‖ * ‖a‖ := by
        refine add_le_add ?_ ?_
        · rw [pow_succ']
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        · rw [pow_succ]
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = 2 * ‖a‖ * ‖b‖ * ‖b ^ n‖ := by ring
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
  have hzero : b ^ N = 0 := by
    by_contra hne
    have hpos : 0 < ‖b ^ N‖ := norm_pos_iff.mpr hne
    have h3 := le_of_mul_le_mul_right (hb N) hpos
    linarith
  have hdown : ∀ n : ℕ, b ^ (n + 1) = 0 → b ^ n = 0 := by
    intro n hn
    have h4 := key n
    rw [hn, mul_zero, zero_mul, sub_zero] at h4
    exact (smul_eq_zero.mp h4.symm).resolve_left (Nat.cast_add_one_ne_zero n)
  have hall : ∀ n : ℕ, b ^ n = 0 → b ^ 0 = 0 := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun hn => ih (hdown n hn)
  have h0 := hall N hzero
  rw [pow_zero] at h0
  exact one_ne_zero h0
