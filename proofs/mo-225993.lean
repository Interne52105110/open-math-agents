import OMAStatements.S_mo_225993
import Mathlib

/-!
Write c = 2^k * b + 1, so n = a * c with 2 ≤ a < c. The polynomial is linear, P(b) = c and
gcd(n, c) = c, which is a proper factor with √n ≤ c since n < c^2. For the real inequality,
log B ≥ log √n = (log n)/2, so the exponent is at least (log n)/4, and X ≤ n^(1/4 - 0.05) < n^(1/4).
-/

theorem OMA.solution : type_of% @OMA.S_mo_225993.main := by
  intro k a b n hn ha hac hb P B X
  have hdeg : P.natDegree = 1 := Polynomial.natDegree_linear (pow_ne_zero k (by norm_num))
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 ^ k * b + 1 := ⟨_, rfl⟩
  rw [← hc] at hn hac
  have hc3 : 3 ≤ c := by omega
  have hn6 : 6 ≤ n := by rw [hn]; nlinarith
  have hnc : n < c * c := by rw [hn]; nlinarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log n := Real.log_pos hn1
  have hsq : Real.sqrt n ≤ (B : ℝ) := Int.le_ceil _
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hlogB : Real.log n / 2 ≤ Real.log B := by
    rw [← Real.log_sqrt hn0.le]
    exact Real.log_le_log hsqpos hsq
  refine ⟨hdeg, ?_, ?_⟩
  · rw [hdeg, Nat.cast_one, one_mul]
    have hX : (X : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - 0.05) := Int.floor_le _
    have hlt : (n : ℝ) ^ ((1 : ℝ) / 4 - 0.05) < (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)
    have heq : (n : ℝ) ^ ((1 : ℝ) / 4) = Real.exp (Real.log n / 4) := by
      rw [Real.rpow_def_of_pos hn0]
      congr 1
      ring
    have hle : Real.log n / 4 ≤ Real.log B ^ 2 / Real.log n := by
      rw [le_div_iff₀ hL]
      nlinarith [mul_le_mul hlogB hlogB (by positivity) (by linarith)]
    calc (X : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - 0.05) := hX
      _ < (n : ℝ) ^ ((1 : ℝ) / 4) := hlt
      _ = Real.exp (Real.log n / 4) := heq
      _ ≤ _ := Real.exp_le_exp.2 hle
  · refine ⟨b, rfl, ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]
      show (b : ℤ) ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / 4 - 0.05)⌋
      exact Int.le_floor.2 (by push_cast; exact hb.le)
    · intro d
      have hev : P.eval (b : ℤ) = (c : ℤ) := by
        rw [hc]
        simp [P]
      have hcn : c ∣ n := by
        rw [hn]
        exact dvd_mul_left c a
      have hd : d = c := by
        show Int.gcd (n : ℤ) (P.eval (b : ℤ)) = c
        rw [hev, Int.gcd_natCast_natCast]
        exact Nat.gcd_eq_right hcn
      rw [hd]
      refine ⟨?_, by omega, by rw [hn]; nlinarith, hcn⟩
      show ⌈Real.sqrt (n : ℝ)⌉ ≤ (c : ℤ)
      apply Int.ceil_le.2
      push_cast
      rw [Real.sqrt_le_left (by positivity)]
      have : (n : ℝ) < (c : ℝ) * c := by exact_mod_cast hnc
      nlinarith
