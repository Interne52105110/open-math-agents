import OMAStatements.S_mo_449320
import Mathlib

/-!
Take A n = c n • 1 with c n = 1 for even n and 2 for odd n, and B n = 1. Both are positive
definite and diagonal. For F of full row rank, with M = F Fᵀ invertible, the statistic is
trace (c • M * M⁻¹) / (n + 1) = c * (n + 1) / (n + 1) = c. The sequence 1, 2, 1, 2, ... has
no limit: its terms at 2N and 2N + 1 cannot both be within 1/2 of the same l.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by
  refine ⟨fun n => (if Even n then (1 : ℝ) else 2) • (1 : Matrix _ _ ℝ), fun _ => 1, ?_, ?_, ?_⟩
  · intro n
    have hc : (0 : ℝ) < if Even n then (1 : ℝ) else 2 := by
      split_ifs <;> norm_num
    refine ⟨Matrix.PosDef.one.smul hc, Matrix.PosDef.one, ?_⟩
    intro i j hij
    refine ⟨?_, Matrix.one_apply_ne hij⟩
    simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
  · intro n F hF
    simp only [OMA.S_mo_449320.statistic, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ hF, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel_right₀ _ (by positivity)]
  · rintro ⟨l, hl⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl (1 / 2) (by norm_num)
    have h1 : dist (if Even (2 * N) then (1 : ℝ) else 2) l < 1 / 2 := hN (2 * N) (by omega)
    have h2 : dist (if Even (2 * N + 1) then (1 : ℝ) else 2) l < 1 / 2 :=
      hN (2 * N + 1) (by omega)
    rw [if_pos (even_two_mul N), Real.dist_eq, abs_lt] at h1
    rw [if_neg (Nat.not_even_two_mul_add_one N), Real.dist_eq, abs_lt] at h2
    linarith [h1.1, h2.2]
