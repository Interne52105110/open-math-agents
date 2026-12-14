import OMAStatements.S_mo_391092
import Mathlib

/-!
Separate the two character signs. The representation gives a direct
bound in one case. In the other, write t for log log D and compare
the square root term with t to get explicit eventual bounds.
-/

open OMA.S_mo_391092 in
theorem OMA.solution : type_of% @OMA.S_mo_391092.main := by
  have twist (p m : ℕ) (χ : ℤ → ℤ) (hm : ∀ x y, χ (x * y) = χ x * χ y)
      (hs : χ (-1) = -1) (h : χ m = 1 ∨ χ m = -1) :
      χ (-((p * m * m : ℕ) : ℤ)) = -χ p := by
    rw [← neg_one_mul, hm, hs, Nat.cast_mul, hm, Nat.cast_mul, hm]
    rcases h with h | h <;> rw [h] <;> ring
  have bound (p n D : ℕ) (a b : ℤ) (hp : p.Prime) (hn : 1 ≤ n)
      (he : a * a + (D : ℤ) * (b * b) = 4 * ((p ^ n : ℕ) : ℤ))
      (hc : ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) : b ≠ 0 ∧ D ≤ 4 * p ^ n := by
    have hb : b ≠ 0 := by
      rintro rfl
      apply hc
      refine ⟨?_, dvd_zero _⟩
      simp only [mul_zero, add_zero] at he
      have hd : (p : ℤ) ∣ a * a := by
        rw [he, Nat.cast_pow]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : n ≠ 0)) _
      exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).elim id id
    refine ⟨hb, ?_⟩
    have h1 : (1 : ℤ) ≤ b * b := by
      have := mul_self_pos.mpr hb
      omega
    have h2 : (D : ℤ) ≤ 4 * ((p ^ n : ℕ) : ℤ) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg D), sq_nonneg a]
    exact_mod_cast h2
  have large (B : ℝ) (hb : 0 < B) :
      ∃ d : ℝ, Real.exp 1 < d ∧ ∀ D, d ≤ D → 0 < Real.log D ∧ B ≤ Real.log (Real.log D) := by
    refine ⟨Real.exp (Real.exp B), Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr hb), ?_⟩
    intro D hd
    have h := Real.log_le_log (Real.exp_pos _) hd
    rw [Real.log_exp] at h
    exact ⟨lt_of_lt_of_le (Real.exp_pos B) h, by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h⟩
  have grow (c M : ℝ) (hc : 0 < c) :
      ∃ d : ℝ, Real.exp 1 < d ∧ ∀ D, d ≤ D → M < goldfeldBound c 3 1 D := by
    obtain ⟨d, hd, hl⟩ := large (10000 + (M / c)^2) (by positivity)
    refine ⟨d, hd, fun D hD => ?_⟩
    obtain ⟨hlog, ht⟩ := hl D hD
    let t := Real.log (Real.log D)
    let y := Real.sqrt (3 * t)
    have ht' : 10000 + (M / c)^2 ≤ t := ht
    have ht0 : 10000 ≤ t := by nlinarith
    have hy : y ^ 2 = 3 * t := Real.sq_sqrt (by linarith)
    have hy0 : 100 ≤ y := by nlinarith [show 0 ≤ y from Real.sqrt_nonneg _]
    have h1 : M / c < Real.exp (t + -21 * y) := by
      have ht1 : 30 * y ≤ t := by nlinarith
      have ht2 : 4 * (M / c) ≤ t := by nlinarith [sq_nonneg (M / c - 2)]
      linarith [Real.add_one_le_exp (t + -21 * y)]
    rw [div_lt_iff₀ hc, Real.exp_add, show Real.exp t = Real.log D from Real.exp_log hlog] at h1
    norm_num only [goldfeldBound, pow_one, pow_zero, mul_one]
    change M < c * Real.log D * Real.exp (-21 * y)
    linarith
  refine ⟨twist, ?_, ?_, grow, ?_⟩
  · intro p n D a b hp hn _ he hc
    obtain ⟨hb, hd⟩ := bound p n D a b hp hn he hc
    refine ⟨hb, hd, fun h => ?_⟩
    rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)), ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact_mod_cast hd
  · intro c ε hc he
    obtain ⟨d, hd, hl⟩ := large (1 + (c / ε)^2) (by positivity)
    refine ⟨d, hd, fun D hD => ?_⟩
    obtain ⟨_, ht⟩ := hl D hD
    let y := Real.sqrt (3 * Real.log (Real.log D))
    have hy : y^2 = 3 * Real.log (Real.log D) := Real.sq_sqrt (by nlinarith)
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have h1 : c / ε < Real.exp (21 * y) := by
      have hh : c / ε < y := by nlinarith
      linarith [Real.add_one_le_exp (21 * y)]
    rw [div_lt_iff₀ he] at h1
    norm_num only [goldfeldBound, pow_one, pow_zero, mul_one]
    change c * Real.exp (-21 * y) < ε
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_comm ε]
    exact h1
  · intro p m n c d hp hn hc
    obtain ⟨D₀, _, hl⟩ := grow c n hc
    obtain ⟨N, hN⟩ := exists_nat_gt (max d D₀)
    refine ⟨max N (4 * p ^ n), ?_⟩
    intro D χ _ hm hs hχ hsign hsmall hrep
    rcases hsign with h | h
    · obtain ⟨a, b, he, hab⟩ := hrep h
      exact le_max_of_le_right (bound p n D a b hp hn he hab).2
    · by_contra! hD
      have hN' : (N : ℝ) < D := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hD)
      obtain ⟨hd, hd'⟩ := max_lt_iff.mp (hN.trans hN')
      have ht := twist p m χ hm hs hχ
      rw [h, neg_neg] at ht
      exact (hl D hd'.le).not_ge (hsmall ht hd.le).le
