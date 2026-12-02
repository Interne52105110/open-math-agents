import OMAStatements.S_arxiv_2205_14416
import Mathlib

/-!
Write `u = q + z` and `v = q + w`, so that `(1 / u).re = u.re / normSq u` and both real parts are
at least `q`. From `‖z - w‖ ≤ q` one gets `u.re ≤ 2 * v.re` and `normSq v ≤ 4 * normSq u`, the
latter because `q ^ 2 ≤ u.re ^ 2`. Cross-multiplying the two bounds gives the constant `8`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw h
  have h2 : ‖z - w‖ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h2
  have hA : q ≤ q + z.re := by linarith
  have hqA : q ^ 2 ≤ (q + z.re) ^ 2 := pow_le_pow_left₀ hq.le hA 2
  have hre : (z.re - w.re) ^ 2 ≤ q ^ 2 := by nlinarith [mul_self_nonneg (z.im - w.im)]
  have hAB : z.re - w.re ≤ q := (abs_le_of_sq_le_sq' hre hq.le).2
  have hD1 : 0 < (q + z.re) * (q + z.re) + z.im * z.im := by
    nlinarith [mul_self_nonneg z.im]
  have hD2 : 0 < (q + w.re) * (q + w.re) + w.im * w.im := by
    nlinarith [mul_self_nonneg w.im]
  have hN : (q + w.re) * (q + w.re) + w.im * w.im
      ≤ 4 * ((q + z.re) * (q + z.re) + z.im * z.im) := by
    nlinarith [mul_self_nonneg (2 * (q + z.re) - (q + w.re)), mul_self_nonneg (2 * z.im - w.im),
      mul_self_nonneg z.im]
  simp only [one_div, Complex.inv_re, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_add]
  rw [← mul_div_assoc, div_le_div_iff₀ hD1 hD2]
  calc (q + z.re) * ((q + w.re) * (q + w.re) + w.im * w.im)
      ≤ (2 * (q + w.re)) * (4 * ((q + z.re) * (q + z.re) + z.im * z.im)) := by
        refine mul_le_mul ?_ hN hD2.le ?_ <;> linarith
    _ = 8 * (q + w.re) * ((q + z.re) * (q + z.re) + z.im * z.im) := by ring
