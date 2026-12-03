import OMAStatements.S_mo_119009
import Mathlib

/-!
Compare coefficients. Odd coefficients vanish by parity. For the coefficient of `X ^ (2 N)` the
two Cauchy products reduce to sums over `range N`; the cases `N = 0, 1, 2` are computed directly
and for `N = n ≥ 3` the boundary terms are `8 n R 2 R (2n) + R 2 R (2n - 2)` while the middle
terms form exactly the sum of the recurrence, which then gives zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_119009.main := by
  intro k R h2 h4 hrec r hr
  have hcodd : ∀ m, m % 2 = 1 → PowerSeries.coeff m r = 0 := by
    intro m hm
    rw [hr, if_neg]
    rintro ⟨he, _⟩
    rw [Nat.even_iff] at he
    omega
  have hcev : ∀ m, Even m → 2 ≤ m → PowerSeries.coeff m r = R m := by
    intro m h1 h3
    rw [hr, if_pos ⟨h1, h3⟩]
  have hc0 : PowerSeries.coeff 0 r = 0 := by
    rw [hr, if_neg]
    rintro ⟨_, h⟩
    omega
  have hc2 : PowerSeries.coeff 2 r = R 2 := hcev 2 even_two le_rfl
  have hc4 : PowerSeries.coeff 4 r = R 4 := hcev 4 ⟨2, rfl⟩ (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0]
  have hsplit : ∀ (g : ℕ → ℝ) (N : ℕ),
      ∑ p ∈ Finset.range (2 * N), g p = ∑ i ∈ Finset.range N, (g (2 * i) + g (2 * i + 1)) := by
    intro g N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      simp only [Finset.sum_range_succ, ih]
      ring
  have hcoef : ∀ m, PowerSeries.coeff m ((PowerSeries.derivative ℝ r) ^ 2 + r ^ 2) =
      ∑ p ∈ Finset.range (m + 1), PowerSeries.coeff (p + 1) r * ((p : ℝ) + 1) *
        (PowerSeries.coeff (m - p + 1) r * (((m - p : ℕ) : ℝ) + 1)) +
      ∑ p ∈ Finset.range (m + 1), PowerSeries.coeff p r * PowerSeries.coeff (m - p) r := by
    intro m
    rw [pow_two, pow_two, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_derivative]
  have e1 : ∀ N : ℕ, ∑ p ∈ Finset.range (2 * N + 1), PowerSeries.coeff (p + 1) r * ((p : ℝ) + 1) *
        (PowerSeries.coeff (2 * N - p + 1) r * (((2 * N - p : ℕ) : ℝ) + 1)) =
      ∑ i ∈ Finset.range N, 4 * ((i : ℝ) + 1) * ((N : ℝ) - i) * R (2 * i + 2) * R (2 * N - 2 * i) := by
    intro N
    rw [Finset.sum_range_succ, hsplit, hcodd (2 * N + 1) (by omega), zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hcodd (2 * i + 1) (by omega), show 2 * i + 1 + 1 = 2 * i + 2 by ring,
      show 2 * N - (2 * i + 1) + 1 = 2 * N - 2 * i by omega,
      hcev (2 * i + 2) ⟨i + 1, by ring⟩ (by omega), hcev (2 * N - 2 * i) ⟨N - i, by omega⟩ (by omega),
      Nat.cast_sub (show 2 * i + 1 ≤ 2 * N by omega)]
    push_cast
    ring
  have e2 : ∀ N : ℕ, ∑ p ∈ Finset.range (2 * N + 1),
        PowerSeries.coeff p r * PowerSeries.coeff (2 * N - p) r =
      ∑ i ∈ Finset.range N, PowerSeries.coeff (2 * i) r * PowerSeries.coeff (2 * N - 2 * i) r := by
    intro N
    rw [Finset.sum_range_succ, hsplit, Nat.sub_self, hc0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hcodd (2 * i + 1) (by omega), zero_mul, add_zero]
  have alg : ∀ (an a' S n : ℝ), n ≠ 0 → an = -a' / (8 * n) - 1 / (4 * k * n) * S →
      k ≠ 0 → 8 * n * (k / 2) * an + a' * (k / 2) + S = 0 := by
    intro an a' S n hn h hk
    rw [h]
    linear_combination (-(k / 2 * a' + S)) * mul_inv_cancel₀ hn + (-(S * n * n⁻¹)) * mul_inv_cancel₀ hk
  have key : ∀ N : ℕ, k ≠ 0 →
      ∑ i ∈ Finset.range N, 4 * ((i : ℝ) + 1) * ((N : ℝ) - i) * R (2 * i + 2) * R (2 * N - 2 * i) +
      ∑ i ∈ Finset.range N, PowerSeries.coeff (2 * i) r * PowerSeries.coeff (2 * N - 2 * i) r =
        if N = 1 then k ^ 2 else 0 := by
    intro N hk
    match N with
    | 0 => simp
    | 1 =>
      norm_num [Finset.sum_range_succ, hc0, h2]
      ring
    | 2 =>
      norm_num [Finset.sum_range_succ, hc0, hc2, hc4, h2, h4]
      ring
    | t + 3 =>
      have hrec' := hrec (t + 3) (by omega)
      rw [show 2 * (t + 3) - 2 = 2 * (t + 2) by omega, show t + 3 - 2 = t + 1 by omega] at hrec'
      have hIco : Finset.Ico (0 + 1) (t + 2) = Finset.Icc 1 (t + 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      have hterm : ∀ i ∈ Finset.Icc 1 (t + 1),
          4 * ((i : ℝ) + 1) * (((t + 3 : ℕ) : ℝ) - i) * R (2 * i + 2) * R (2 * (t + 3) - 2 * i) +
            PowerSeries.coeff (2 * i) r * PowerSeries.coeff (2 * (t + 3) - 2 * i) r =
          (R (2 * i) + 4 * ((i : ℝ) + 1) * (((t + 3 : ℕ) : ℝ) - i) * R (2 * i + 2)) *
            R (2 * (t + 3) - 2 * i) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        rw [hcev (2 * i) ⟨i, by ring⟩ (by omega),
          hcev (2 * (t + 3) - 2 * i) ⟨t + 3 - i, by omega⟩ (by omega)]
        ring
      rw [if_neg (by omega), ← Finset.sum_add_distrib, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (show 0 < t + 2 by omega), hIco, Finset.sum_congr rfl hterm]
      rw [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, hc0, show 2 * (t + 2) + 2 = 2 * (t + 3) by ring,
        show 2 * (t + 3) - 2 * (t + 2) = 2 by omega, hc2,
        hcev (2 * (t + 2)) ⟨t + 2, by ring⟩ (by omega)]
      have hn : ((t + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have hA := alg _ _ _ _ hn hrec' hk
      push_cast at hA ⊢
      linear_combination hA + (8 * ((t : ℝ) + 3) * R (2 * (t + 3)) + R (2 * (t + 2))) * h2
  by_cases hk : k = 0
  · subst hk
    have hz : ∀ n, R (2 * (n + 1)) = 0 ∧ R (2 * (n + 2)) = 0 := by
      intro n
      induction n with
      | zero =>
        show R 2 = 0 ∧ R 4 = 0
        exact ⟨by rw [h2]; simp, by rw [h4]; simp⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have h := hrec (n + 3) (by omega)
        rw [show 2 * (n + 3) - 2 = 2 * (n + 2) by omega, ih.2] at h
        rw [show n + 1 + 2 = n + 3 by ring, h]
        simp
    have hr0 : r = 0 := by
      refine PowerSeries.ext fun m => ?_
      rw [hr, map_zero, ite_eq_right_iff]
      rintro ⟨⟨j, hj⟩, hm⟩
      rw [show m = 2 * (j - 1 + 1) by omega]
      exact (hz (j - 1)).1
    rw [hr0]
    simp
  refine PowerSeries.ext fun m => ?_
  rw [hcoef m]
  obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [e1 N, e2 N, key N hk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hN : N = 1
    · rw [if_pos hN, if_pos (by omega), mul_one]
    · rw [if_neg hN, if_neg (by omega), mul_zero]
  · have z1 : ∑ p ∈ Finset.range (2 * N + 1 + 1), PowerSeries.coeff (p + 1) r * ((p : ℝ) + 1) *
        (PowerSeries.coeff (2 * N + 1 - p + 1) r * (((2 * N + 1 - p : ℕ) : ℝ) + 1)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_range] at hp
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · rw [hcodd (p + 1) (by omega)]
        ring
      · rw [hcodd (2 * N + 1 - p + 1) (by omega)]
        ring
    have z2 : ∑ p ∈ Finset.range (2 * N + 1 + 1),
        PowerSeries.coeff p r * PowerSeries.coeff (2 * N + 1 - p) r = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_range] at hp
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · rw [hcodd (2 * N + 1 - p) (by omega)]
        ring
      · rw [hcodd p h]
        ring
    rw [z1, z2, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero,
      add_zero]
