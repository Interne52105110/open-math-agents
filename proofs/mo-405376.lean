import OMAStatements.S_mo_405376
import Mathlib

/-!
For a prime p and k ≥ 3 put n = p^k. Since Λ n ≤ log n and log n > 0, the term is at most
n^(-σ) ≤ n^(-1/2) = x^k with x = p^(-1/2) ≤ 3/4. Summing the geometric series over k ≥ 3
gives at most x^3 / (1 - x) ≤ 4 x^3 = 4 p^(-3/2), and the sum of p^(-3/2) over p is bounded by
the convergent series of n^(-3/2). So C = 4 ∑' n, n^(-3/2) works.
-/

theorem OMA.solution : type_of% @OMA.S_mo_405376.main := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine ⟨4 * ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹, fun σ hσ N M => ?_⟩
  have hp_bound : ∀ p : ℕ, p.Prime →
      ∑ k ∈ Finset.Ico 3 M, ArithmeticFunction.vonMangoldt (p ^ k) /
        (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ)) ≤
        4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) ≤ p := by positivity
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (p : ℝ) ^ (1 / (2 : ℝ)) := ⟨_, rfl⟩
    have hr0 : 0 < r := by
      rw [hr]
      exact Real.rpow_pos_of_pos (by linarith) _
    have hr2 : r ^ 2 = p := by
      rw [hr, ← Real.sqrt_eq_rpow, Real.sq_sqrt hp0]
    have hr43 : 4 / 3 ≤ r := by nlinarith
    have hx0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
    have hxr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    have hx34 : r⁻¹ ≤ 3 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hr43 hx0]
    have hterm : ∀ k ∈ Finset.Ico 3 M, ArithmeticFunction.vonMangoldt (p ^ k) /
        (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ)) ≤ r⁻¹ ^ k := by
      intro k hk
      have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
      have hn1 : (1 : ℝ) < ((p ^ k : ℕ) : ℝ) := by
        push_cast
        exact one_lt_pow₀ hp1 (by omega)
      have hlog : 0 < Real.log ((p ^ k : ℕ) : ℝ) := Real.log_pos hn1
      have hpos : 0 < ((p ^ k : ℕ) : ℝ) ^ σ := Real.rpow_pos_of_pos (by linarith) σ
      calc _ ≤ Real.log ((p ^ k : ℕ) : ℝ) /
              (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
              (mul_pos hpos hlog).le
        _ = (((p ^ k : ℕ) : ℝ) ^ σ)⁻¹ := div_mul_cancel_right₀ hlog.ne' _
        _ ≤ (((p ^ k : ℕ) : ℝ) ^ (1 / (2 : ℝ)))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith))
        _ = r⁻¹ ^ k := by
            rw [inv_pow, hr, Real.rpow_pow_comm hp0]
            push_cast
            rfl
    calc _ ≤ ∑ k ∈ Finset.Ico 3 M, r⁻¹ ^ k := Finset.sum_le_sum hterm
      _ ≤ r⁻¹ ^ 3 / (1 - r⁻¹) := geom_sum_Ico_le_of_lt_one hx0 (by linarith)
      _ ≤ 4 * r⁻¹ ^ 3 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg (pow_nonneg hx0 3) (by linarith : (0 : ℝ) ≤ 3 / 4 - r⁻¹)]
      _ = 4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
          rw [inv_pow, hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0]
          norm_num
  calc _ ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime, 4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
        Finset.sum_le_sum fun p hp => hp_bound p (Finset.mem_filter.mp hp).2
    _ = 4 * ∑ p ∈ (Finset.range N).filter Nat.Prime, ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ 4 * ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        gcongr
        exact hsum.sum_le_tsum _ (fun n _ => by positivity)
