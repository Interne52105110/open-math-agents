import OMAStatements.S_arxiv_2103_02115
import Mathlib

/-!
Both roots have norm r with r ^ 2 = n, and u - v is nonzero. The divided difference
equals the geometric sum of u ^ i * v ^ (m - 1 - i), so its norm is at most m * r ^ (m - 1),
which is at most m * r ^ m since r is at least 1, and m < 2 ^ m gives the bound by
2 * (2 r) ^ m = 2 * (4 n) ^ (m / 2).
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hD : 0 < 4 * (n : ℝ) - (t : ℝ) ^ 2 := by
    have h : ((t ^ 2 : ℤ) : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast ht
    push_cast at h
    linarith
  have hss := Real.mul_self_sqrt hD.le
  have hs := Real.sqrt_pos.2 hD
  set s := Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) with hs_def
  set u := OMA.S_arxiv_2103_02115.quadraticRoot t n 1 with hu_def
  set v := OMA.S_arxiv_2103_02115.quadraticRoot t n (-1) with hv_def
  have hure : u.re = t / 2 := rfl
  have huim : u.im = s / 2 := by
    show (1 : ℝ) * s / 2 = s / 2
    ring
  have hvre : v.re = t / 2 := rfl
  have hvim : v.im = -(s / 2) := by
    show (-1 : ℝ) * s / 2 = -(s / 2)
    ring
  have hT : OMA.S_arxiv_2103_02115.traceFactor (m + 1) t n = (u ^ m - v ^ m) / (u - v) := by
    simp only [OMA.S_arxiv_2103_02115.traceFactor, Nat.add_sub_cancel]
    rfl
  have huv : u - v ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.zero_im, huim, hvim] at this
    linarith
  have hnu : ‖u‖ ^ 2 = n := by
    rw [Complex.sq_norm, Complex.normSq_apply, hure, huim]
    nlinarith
  have hnv : ‖v‖ = ‖u‖ := by
    have h2 : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        hure, huim, hvre, hvim]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h2
  set r := ‖u‖ with hr_def
  have hr0 : 0 ≤ r := norm_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < n := by nlinarith [sq_nonneg (t : ℝ)]
    have h' : 0 < n := by exact_mod_cast this
    exact_mod_cast h'
  have hr1 : 1 ≤ r := by nlinarith
  have hsum : (u ^ m - v ^ m) / (u - v) = ∑ i ∈ range m, u ^ i * v ^ (m - 1 - i) := by
    rw [← geom_sum₂_mul, mul_div_cancel_right₀ _ huv]
  have hle : ‖∑ i ∈ range m, u ^ i * v ^ (m - 1 - i)‖ ≤ m * r ^ (m - 1) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ range m, ‖u ^ i * v ^ (m - 1 - i)‖ = r ^ (m - 1) := by
      intro i hi
      rw [mem_range] at hi
      rw [norm_mul, norm_pow, norm_pow, hnv, ← pow_add]
      congr 1
      omega
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  have hpow : (4 * (n : ℝ)) ^ (((↑(m + 1) : ℝ) - 1) / 2) = (2 * r) ^ m := by
    have h4 : 4 * (n : ℝ) = (2 * r) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    rw [h4, ← Real.rpow_mul (by positivity)]
    push_cast
    rw [show (2 : ℝ) * ((m + 1 - 1) / 2) = (m : ℝ) by ring, Real.rpow_natCast]
  rw [hT, hsum, hpow]
  refine hle.trans_lt ?_
  have h1 : r ^ (m - 1) ≤ r ^ m := pow_le_pow_right₀ hr1 (by omega)
  have h2 : (m : ℝ) < 2 ^ m := by exact_mod_cast m.lt_two_pow_self
  have h3 : 0 < r ^ m := by positivity
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
