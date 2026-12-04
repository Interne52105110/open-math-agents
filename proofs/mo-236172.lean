import OMAStatements.S_mo_236172
import Mathlib

/-!
Suppose such a `C` exists and put `K = C 1`. Choose `b = 1 / (2 (K² + 1))` and `a = √(1 - b²)`,
so that `a² + b² = 1`, `0 < a ≤ 1` and `K² b < 1`. The inequality gives, after squaring,
`2 (a + b) ≤ K² a b ≤ K² b < 1`, while `a + b ≥ a² + b² = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236172.main := by
  rintro ⟨C, hC⟩
  have hK := sq_nonneg (C 1)
  obtain ⟨b, hb0, hb1, hbK⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 2 ∧ C 1 ^ 2 * b < 1 := by
    refine ⟨1 / (2 * (C 1 ^ 2 + 1)), by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
  have h1 : 0 ≤ 1 - b ^ 2 := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt (1 - b ^ 2) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = 1 - b ^ 2 := by rw [ha]; exact Real.sq_sqrt h1
  have ha0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.mpr (by nlinarith)
  have ha1 : a ≤ 1 := by rw [ha]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg b])
  have e : a ^ 2 + b ^ 2 = 1 := by rw [ha2]; ring
  have h := hC a b ha0 hb0
  rw [e, Real.sqrt_one] at h
  have h2 : 2 * (a + b) ≤ (C 1 * Real.sqrt (a * b)) ^ 2 := by
    calc 2 * (a + b) = Real.sqrt (2 * (a + b)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ (C 1 * Real.sqrt (a * b)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (mul_pos ha0 hb0).le] at h2
  have h3 : C 1 ^ 2 * (a * b) ≤ C 1 ^ 2 * b := mul_le_mul_of_nonneg_left (by nlinarith) hK
  have h4 : a ^ 2 ≤ a := by nlinarith
  have h5 : b ^ 2 ≤ b := by nlinarith
  linarith
