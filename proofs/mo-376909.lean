import OMAStatements.S_mo_376909
import Mathlib

/-!
Mix a geometric law q n = (1/2)^n / 2 (full support, mean 1, second moment M/2) with a
point mass at 1: p n = ε q n + (1 - ε) [n = 1] with ε = 1/(M+2). Then the mean is 1 and
the second moment is ε M / 2 + 1 - ε < 2, so the variance is below the mean.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  have g0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
  have g1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    rwa [show (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 by norm_num] at h
  obtain ⟨M, g2⟩ : ∃ M, HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) M :=
    ⟨_, (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)).hasSum⟩
  have hM : 0 ≤ M := g2.nonneg (fun n => by positivity)
  obtain ⟨ε, hε0, hε1, hεM⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * M < 1 := by
    refine ⟨1 / (M + 2), div_pos one_pos (by linarith), ?_, ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
      linarith
  have δ : HasSum (fun n : ℕ => if n = 1 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 1 1
  have δ1 : HasSum (fun n : ℕ => (n : ℝ) * if n = 1 then (1 : ℝ) else 0) 1 := by
    rw [show (fun n : ℕ => (n : ℝ) * if n = 1 then (1 : ℝ) else 0) =
        fun n : ℕ => if n = 1 then (1 : ℝ) else 0 from funext fun n => by
      split_ifs with h
      · simp [h]
      · simp]
    exact δ
  have δ2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * if n = 1 then (1 : ℝ) else 0) 1 := by
    rw [show (fun n : ℕ => (n : ℝ) ^ 2 * if n = 1 then (1 : ℝ) else 0) =
        fun n : ℕ => if n = 1 then (1 : ℝ) else 0 from funext fun n => by
      split_ifs with h
      · simp [h]
      · simp]
    exact δ
  refine ⟨fun n => ε / 2 * (1 / 2 : ℝ) ^ n + (1 - ε) * (if n = 1 then (1 : ℝ) else 0),
    ε / 2 * 2 + (1 - ε) * 1, ε / 2 * M + (1 - ε) * 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have h1 : 0 ≤ (1 - ε) * (if n = 1 then (1 : ℝ) else 0) :=
      mul_nonneg (by linarith) (by split_ifs <;> norm_num)
    have h2 : 0 < ε / 2 * (1 / 2 : ℝ) ^ n := by positivity
    linarith
  · have h := (g0.mul_left (ε / 2)).add (δ.mul_left (1 - ε))
    rwa [show ε / 2 * 2 + (1 - ε) * 1 = 1 by ring] at h
  · have h := (g1.mul_left (ε / 2)).add (δ1.mul_left (1 - ε))
    rw [show (fun n : ℕ => (n : ℝ) * (ε / 2 * (1 / 2 : ℝ) ^ n +
        (1 - ε) * (if n = 1 then (1 : ℝ) else 0))) =
        fun n : ℕ => ε / 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) +
        (1 - ε) * ((n : ℝ) * if n = 1 then (1 : ℝ) else 0) from funext fun n => by ring]
    exact h
  · have h := (g2.mul_left (ε / 2)).add (δ2.mul_left (1 - ε))
    rw [show (fun n : ℕ => (n : ℝ) ^ 2 * (ε / 2 * (1 / 2 : ℝ) ^ n +
        (1 - ε) * (if n = 1 then (1 : ℝ) else 0))) =
        fun n : ℕ => ε / 2 * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) +
        (1 - ε) * ((n : ℝ) ^ 2 * if n = 1 then (1 : ℝ) else 0) from funext fun n => by ring]
    exact h
  · nlinarith
