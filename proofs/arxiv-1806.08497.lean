import OMAStatements.S_arxiv_1806_08497
import Mathlib

/-!
Both parts are geometric series. In the first, the general term is
`exp (l - t) * (exp l * (1 - exp (-t))) ^ k` and the hypothesis says that the ratio is less than 1.
In the second, the tail sum equals `(1 - exp (-2)) ^ m`, which is at most
`exp (m * log (1 - exp (-2)) / 2)` because the logarithm is negative.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08497.main := by
  constructor
  · intro t l ht _ hcase
    have hq0 : 0 ≤ 1 - Real.exp (-t) := by
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hr0 : 0 ≤ Real.exp l * (1 - Real.exp (-t)) := mul_nonneg (Real.exp_pos l).le hq0
    have hr1 : Real.exp l * (1 - Real.exp (-t)) < 1 := by
      rcases hq0.eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact one_pos
      · have hl : l < -Real.log (1 - Real.exp (-t)) := by
          rcases hcase with h0 | h1
          · exfalso
            rw [h0] at h
            simp at h
          · exact h1
        have h2 : Real.exp l < Real.exp (-Real.log (1 - Real.exp (-t))) :=
          Real.exp_lt_exp.mpr hl
        rw [Real.exp_neg, Real.exp_log h] at h2
        calc Real.exp l * (1 - Real.exp (-t))
            < (1 - Real.exp (-t))⁻¹ * (1 - Real.exp (-t)) := mul_lt_mul_of_pos_right h2 h
          _ = 1 := inv_mul_cancel₀ h.ne'
    have hgeo := hasSum_geometric_of_lt_one hr0 hr1
    have hterm : (fun k : ℕ => Real.exp (l * (k + 1)) * OMA.S_arxiv_1806_08497.law t k) =
        fun k : ℕ => Real.exp l * Real.exp (-t) * (Real.exp l * (1 - Real.exp (-t))) ^ k := by
      funext k
      unfold OMA.S_arxiv_1806_08497.law
      rw [show l * ((k : ℝ) + 1) = (k : ℝ) * l + l by ring, Real.exp_add, Real.exp_nat_mul]
      rw [mul_pow]
      ring
    have hA : Real.exp l * Real.exp (-l) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hB : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hd : (1 - Real.exp l * (1 - Real.exp (-t))) *
        (1 - Real.exp l * (1 - Real.exp (-t)))⁻¹ = 1 :=
      mul_inv_cancel₀ (by linarith : (0 : ℝ) < 1 - Real.exp l * (1 - Real.exp (-t))).ne'
    have hval : Real.exp l * Real.exp (-t) * (1 - Real.exp l * (1 - Real.exp (-t)))⁻¹ =
        (1 + Real.exp (t - l) - Real.exp t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [sub_eq_add_neg t l, Real.exp_add]
      linear_combination hd +
        ((1 - Real.exp l * (1 - Real.exp (-t)))⁻¹ * Real.exp t * Real.exp (-t)) * hA +
        ((1 - Real.exp l * (1 - Real.exp (-t)))⁻¹ -
          Real.exp l * (1 - Real.exp l * (1 - Real.exp (-t)))⁻¹) * hB
    rw [hterm, ← hval]
    exact hgeo.mul_left _
  · have hq1 : 1 - Real.exp (-2) < 1 := by linarith [Real.exp_pos (-2)]
    have hqpos : 0 < 1 - Real.exp (-2) := by
      have h1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hL : Real.log (1 - Real.exp (-2)) < 0 := Real.log_neg hqpos hq1
    have hE : Real.exp (-2) ≠ 0 := (Real.exp_pos _).ne'
    refine ⟨Real.exp (-(Real.log (1 - Real.exp (-2)) / 2)),
      fun m => ⟨(1 - Real.exp (-2)) ^ m, ?_, ?_⟩⟩
    · have hgeo := (hasSum_geometric_of_lt_one hqpos.le hq1).mul_left
        (Real.exp (-2) * (1 - Real.exp (-2)) ^ m)
      have hfun : (fun k : ℕ => OMA.S_arxiv_1806_08497.law 2 (m + k)) =
          fun k : ℕ => Real.exp (-2) * (1 - Real.exp (-2)) ^ m * (1 - Real.exp (-2)) ^ k := by
        funext k
        unfold OMA.S_arxiv_1806_08497.law
        ring
      have hval : Real.exp (-2) * (1 - Real.exp (-2)) ^ m * (1 - (1 - Real.exp (-2)))⁻¹ =
          (1 - Real.exp (-2)) ^ m := by
        rw [sub_sub_cancel, mul_comm (Real.exp (-2)) ((1 - Real.exp (-2)) ^ m), mul_assoc,
          mul_inv_cancel₀ hE, mul_one]
      rw [hval] at hgeo
      rw [hfun]
      exact hgeo
    · have hqm : (1 - Real.exp (-2)) ^ m = Real.exp (m * Real.log (1 - Real.exp (-2))) := by
        rw [Real.exp_nat_mul, Real.exp_log hqpos]
      have hm : (0 : ℝ) ≤ (m : ℝ) * -Real.log (1 - Real.exp (-2)) :=
        mul_nonneg (Nat.cast_nonneg m) (neg_nonneg.mpr hL.le)
      rw [hqm, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
