import OMAStatements.S_mo_334813
import Mathlib

/-!
Part 1: `(λ d)^(2-n) = λ^(2-n) d^(2-n)` and `λ^(2-n) > 0`.
Part 2: with `e = n - 2 > 0`, the hypothesis `C⁻¹ ≤ u^(2/e)` gives `u⁻¹ ≤ C^(e/2)`,
and `d' ≤ C d` gives `d^(-e) ≤ C^e d'^(-e)`; multiply the bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334813.main := by
  intro M n A d G hn hA hG
  refine ⟨?_, ?_⟩
  · intro lam hl p q hd
    rw [Real.mul_rpow hl.le hd.le, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl _)]
    have := mul_le_mul_of_nonneg_left (hG p q hd)
      (Real.rpow_pos_of_pos hl ((2 : ℝ) - (n : ℝ))).le
    linarith
  · intro C u d' hC hu hu' hd' p q hd
    have he : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2n : (2 : ℝ) - (n : ℝ) = -((n : ℝ) - 2) := by ring
    rw [h2n] at hG ⊢
    set e := (n : ℝ) - 2
    have hX : 0 < C ^ (e / 2) := Real.rpow_pos_of_pos hC _
    have hCe : 0 < C ^ e := Real.rpow_pos_of_pos hC _
    have hui : ∀ x : M, (u x)⁻¹ ≤ C ^ (e / 2) := by
      intro x
      have h1 := Real.rpow_le_rpow (inv_nonneg.2 hC.le) (hu' x) (by linarith : (0 : ℝ) ≤ e / 2)
      have h22 : 2 / e * (e / 2) = 1 := by
        rw [div_mul_div_comm, mul_comm (2 : ℝ) e, div_self (by positivity)]
      rw [Real.inv_rpow hC.le, ← Real.rpow_mul (hu x).le, h22, Real.rpow_one] at h1
      exact inv_le_of_inv_le₀ hX h1
    obtain ⟨hd1, hd2⟩ := hd' p q hd
    have hdpos : 0 < d' p q := lt_of_lt_of_le (mul_pos (inv_pos.2 hC) hd) hd1
    have key : (d p q) ^ (-e) ≤ C ^ e * (d' p q) ^ (-e) := by
      rw [Real.rpow_neg hd.le, Real.rpow_neg hdpos.le]
      have h3 : d' p q ^ e ≤ C ^ e * d p q ^ e := by
        rw [← Real.mul_rpow hC.le hd.le]
        exact Real.rpow_le_rpow hdpos.le hd2 he.le
      have h4 : (C ^ e * d p q ^ e)⁻¹ ≤ (d' p q ^ e)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hdpos _) h3
      calc (d p q ^ e)⁻¹ = C ^ e * ((C ^ e)⁻¹ * (d p q ^ e)⁻¹) := by
            rw [← mul_assoc, mul_inv_cancel₀ hCe.ne', one_mul]
        _ ≤ C ^ e * (d' p q ^ e)⁻¹ := by
            rw [← mul_inv]
            exact mul_le_mul_of_nonneg_left h4 hCe.le
    have hC2 : C ^ (2 * e) = C ^ e * C ^ e := by rw [two_mul, Real.rpow_add hC]
    have hCe2 : C ^ (e / 2) * C ^ (e / 2) = C ^ e := by rw [← Real.rpow_add hC, add_halves]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (hu p)), abs_of_pos (inv_pos.2 (hu q))]
    calc (u p)⁻¹ * (u q)⁻¹ * |G p q| ≤ C ^ (e / 2) * C ^ (e / 2) * (A * d p q ^ (-e)) :=
          mul_le_mul (mul_le_mul (hui p) (hui q) (inv_nonneg.2 (hu q).le) hX.le) (hG p q hd)
            (abs_nonneg _) (mul_nonneg hX.le hX.le)
      _ = C ^ e * A * d p q ^ (-e) := by rw [hCe2]; ring
      _ ≤ C ^ e * A * (C ^ e * d' p q ^ (-e)) := mul_le_mul_of_nonneg_left key (mul_nonneg hCe.le hA)
      _ = C ^ (2 * e) * A * d' p q ^ (-e) := by rw [hC2]; ring
