import OMAStatements.S_mo_347929
import Mathlib

/-!
Evaluate the composite with the inverse on two distinct points to
bound each product below. Bound both composite constants by the product
of the maxima and apply monotonicity of the logarithm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_347929.main := by
  intro X Y Z _ _ _ _ f g a b c d ha hb hc hd
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have bound {A B : Type} [MetricSpace A] [MetricSpace B] (u : A ≃ B)
      {s t : NNReal} (hs : LipschitzWith s u) (ht : LipschitzWith t u.symm)
      {i j : A} (h : i ≠ j) : 1 ≤ (s : ℝ) * t := by
    have e := (ht.comp hs).dist_le_mul i j
    simp only [Function.comp_apply, Equiv.symm_apply_apply, NNReal.coe_mul] at e
    apply le_of_mul_le_mul_right _ (dist_pos.mpr h)
    rw [one_mul, mul_comm (s : ℝ)]
    exact e
  have ab := bound f ha hb hxy
  have cd := bound g hc hd (f.injective.ne hxy)
  have mx {s t : ℝ} (_hs : 0 ≤ s) (ht : 0 ≤ t) (h : 1 ≤ s * t) : 1 ≤ max s t := by
    by_contra! h'
    rw [max_lt_iff] at h'
    nlinarith [mul_le_mul_of_nonneg_right h'.1.le ht]
  have A := mx a.coe_nonneg b.coe_nonneg ab
  have B := mx c.coe_nonneg d.coe_nonneg cd
  refine ⟨ab, Real.log_nonneg A, hc.comp ha, hb.comp hd, ?_⟩
  rw [← Real.log_mul (by linarith : max (a : ℝ) b ≠ 0) (by linarith : max (c : ℝ) d ≠ 0),
    NNReal.coe_mul, NNReal.coe_mul]
  have pa : 0 < (a : ℝ) := by by_contra! e; nlinarith [b.coe_nonneg]
  have pc : 0 < (c : ℝ) := by by_contra! e; nlinarith [d.coe_nonneg]
  apply Real.log_le_log (lt_of_lt_of_le (mul_pos pc pa) (le_max_left _ _))
  apply max_le
  · rw [mul_comm (c : ℝ)]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) c.coe_nonneg (by linarith)
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) d.coe_nonneg (by linarith)
