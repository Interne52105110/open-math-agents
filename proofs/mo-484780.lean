import OMAStatements.S_mo_484780
import Mathlib

/-!
Take the base-8 number a = T 0 / 8 whose digit at position n+1 is 4 when n is prime and 1
otherwise, where T k = sum over m of e (m+k) / 8^m. Then 8^k a = N + T k / 8 with N an integer,
and T k lies in (4, 8) when k is prime and in (1, 2) otherwise, so sin (2 pi 8^k a) = sin (pi T k / 4)
is negative exactly at primes and positive elsewhere. For negative z the second positive part is
positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_484780.main := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ n, e n = if n.Prime then 4 else 1 := ⟨_, fun _ => rfl⟩
  have he1 : ∀ n, 1 ≤ e n := by
    intro n
    rw [he]
    split_ifs <;> norm_num
  have he4 : ∀ n, e n ≤ 4 := by
    intro n
    rw [he]
    split_ifs <;> norm_num
  have hg : Summable (fun m : ℕ => ((1:ℝ)/8) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgs : ∑' m : ℕ, ((1:ℝ)/8) ^ m = 8/7 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hS : ∀ k, Summable (fun m : ℕ => e (m + k) * ((1:ℝ)/8) ^ m) := by
    intro k
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (hg.mul_left 4)
    · exact mul_nonneg (by linarith [he1 (m+k)]) (by positivity)
    · exact mul_le_mul_of_nonneg_right (he4 _) (by positivity)
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ k, T k = ∑' m : ℕ, e (m + k) * ((1:ℝ)/8) ^ m :=
    ⟨_, fun _ => rfl⟩
  have hTlo : ∀ k, 8/7 ≤ T k := by
    intro k
    rw [hT, ← hgs]
    refine Summable.tsum_le_tsum (fun m => ?_) hg (hS k)
    exact le_mul_of_one_le_left (by positivity) (he1 _)
  have hThi : ∀ k, T k ≤ 32/7 := by
    intro k
    rw [hT]
    calc ∑' m : ℕ, e (m + k) * ((1:ℝ)/8) ^ m ≤ ∑' m : ℕ, 4 * ((1:ℝ)/8) ^ m :=
          Summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_right (he4 _) (by positivity))
            (hS k) (hg.mul_left 4)
      _ = 32/7 := by
          rw [tsum_mul_left, hgs]
          norm_num
  have hrec : ∀ k, T k = e k + T (k+1) / 8 := by
    intro k
    have h8 : ∀ m : ℕ, e (m + 1 + k) * ((1:ℝ)/8) ^ (m+1)
        = (1/8) * (e (m + (k+1)) * ((1:ℝ)/8) ^ m) := by
      intro m
      rw [show m + 1 + k = m + (k+1) by ring, pow_succ]
      ring
    rw [hT, hT, (hS k).tsum_eq_zero_add, tsum_congr h8, tsum_mul_left]
    simp only [zero_add, pow_zero, mul_one]
    ring
  have hint : ∀ k : ℕ, ∃ N : ℤ, (8:ℝ)^k * (T 0 / 8) = N + T k / 8 := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨j, hj⟩ : ∃ j : ℤ, e k = j := by
        rw [he]
        split_ifs
        exacts [⟨4, by norm_num⟩, ⟨1, by norm_num⟩]
      refine ⟨8 * N + j, ?_⟩
      push_cast
      linear_combination 8 * hN + hrec k + hj
  have hpp : ∀ x : ℝ, OMA.S_mo_484780.positivePart x = (x + |x|)/2 := by
    intro x
    unfold OMA.S_mo_484780.positivePart
    rw [Real.sqrt_sq_eq_abs]
  refine ⟨T 0 / 8, fun z => ?_⟩
  unfold OMA.S_mo_484780.primeZero
  rw [hpp, hpp]
  rcases lt_or_ge z 0 with hz | hz
  · constructor
    · intro h
      have hz' : (z:ℝ) < 0 := by exact_mod_cast hz
      have h1 : |(-(z:ℝ))| = -z := abs_of_pos (by linarith)
      rw [h1] at h
      generalize Real.sin _ = s at h
      have := neg_abs_le s
      linarith
    · rintro ⟨h, _⟩
      omega
  · lift z to ℕ using hz with k
    simp only [Int.cast_natCast, Int.toNat_natCast, Real.rpow_natCast]
    obtain ⟨N, hN⟩ := hint k
    have harg : 2 * Real.pi * (8:ℝ)^k * (T 0 / 8) = Real.pi * T k / 4 + N * (2 * Real.pi) := by
      linear_combination (2 * Real.pi) * hN
    rw [harg, Real.sin_add_int_mul_two_pi]
    have hk0 : -(k:ℝ) + |-(k:ℝ)| = 0 := by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      ring
    rw [hk0]
    have key : ∀ s : ℝ, (s + |s|)/2 + 0/2 = 0 ↔ s ≤ 0 := by
      intro s
      constructor
      · intro h
        by_contra hc
        rw [not_le] at hc
        rw [abs_of_pos hc] at h
        linarith
      · intro h
        rw [abs_of_nonpos h]
        ring
    rw [key]
    have hrk := hrec k
    have hlo := hTlo (k+1)
    have hhi := hThi (k+1)
    by_cases hp : k.Prime
    · have hek : e k = 4 := by rw [he, if_pos hp]
      have hneg : Real.sin (Real.pi * T k / 4) < 0 := by
        have hA : 0 < Real.pi * T k / 4 - Real.pi := by
          have := mul_pos Real.pi_pos (show (0:ℝ) < T k - 4 by linarith)
          linarith
        have hB : Real.pi * T k / 4 - Real.pi < Real.pi := by
          have := mul_neg_of_pos_of_neg Real.pi_pos (show T k - 8 < 0 by linarith)
          linarith
        have := Real.sin_pos_of_pos_of_lt_pi hA hB
        rw [Real.sin_sub_pi] at this
        linarith
      exact ⟨fun _ => ⟨by omega, hp⟩, fun _ => hneg.le⟩
    · have hek : e k = 1 := by rw [he, if_neg hp]
      have hpos : 0 < Real.sin (Real.pi * T k / 4) := by
        have hA : 0 < Real.pi * T k / 4 := by
          have := mul_pos Real.pi_pos (show (0:ℝ) < T k by linarith)
          linarith
        have hB : Real.pi * T k / 4 < Real.pi := by
          have := mul_neg_of_pos_of_neg Real.pi_pos (show T k - 4 < 0 by linarith)
          linarith
        exact Real.sin_pos_of_pos_of_lt_pi hA hB
      exact ⟨fun h => absurd h (not_le.2 hpos), fun h => absurd h.2 hp⟩
