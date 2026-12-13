import OMAStatements.S_mo_90909
import Mathlib

/-!
Use the triangle inequality for convex combinations and continuity for closedness.
Cauchy–Schwarz gives the inclusion of the smaller ball.
-/

open OMA.S_mo_90909 in
theorem OMA.solution : type_of% @OMA.S_mo_90909.main := by
  intro H _ _ S hs δ hδ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    constructor
    · apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      nlinarith [hx.1, hy.1]
    · intro z hz
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  · intro x hx
    refine ⟨by rw [norm_neg]; exact hx.1, ?_⟩
    intro a ha
    rw [inner_neg_left, abs_neg]
    exact hx.2 a ha
  · unfold truncBall
    rw [Set.ofPred_and]
    apply (isClosed_le continuous_norm continuous_const).inter
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const).abs continuous_const
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨by linarith, ?_⟩
    intro a ha
    exact (abs_real_inner_le_norm x a).trans (by rw [hs a ha, mul_one]; exact hx)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.1
