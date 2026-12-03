import OMAStatements.S_mo_217688
import Mathlib

/-!
The gradient vanishes at the local maximum `c`, so `c` is a fixed point of the update map `T`.
On the closed ball the derivative of `T` has norm at most `q < 1`, so by the mean value
inequality `‖T y - c‖ ≤ q ‖y - c‖`; the ball is invariant and the iterates converge
geometrically to `c`.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_217688.main := by
  intro m N σ η z c r q _ _ hr hq hmax hder x hx
  set g := gradient (OMA.S_mo_217688.objective σ z) with hg_def
  set T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun y => y + η • g y with hT
  have hgc : g c = 0 := by
    rw [hg_def, gradient, hmax.fderiv_eq_zero, map_zero]
  have hTc : T c = c := by simp [hT, hgc]
  have hderiv : ∀ y ∈ Metric.closedBall c r,
      HasFDerivWithinAt T (ContinuousLinearMap.id ℝ _ + η • fderiv ℝ g y)
        (Metric.closedBall c r) y := fun y hy =>
    ((hasFDerivAt_id y).add ((hder y hy).1.hasFDerivAt.const_smul η)).hasFDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall c r,
      ‖ContinuousLinearMap.id ℝ _ + η • fderiv ℝ g y‖ ≤ (q : ℝ) := fun y hy => by
    have := (hder y hy).2
    rw [← NNReal.coe_le_coe, coe_nnnorm] at this
    exact this
  have hcB : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  have hq1 : (q : ℝ) < 1 := by exact_mod_cast hq
  have key : ∀ y ∈ Metric.closedBall c r, ‖T y - c‖ ≤ q * ‖y - c‖ := fun y hy => by
    have := (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderiv hbound hcB hy
    rwa [hTc] at this
  have hit : ∀ n : ℕ, T^[n] x ∈ Metric.closedBall c r ∧
      ‖T^[n] x - c‖ ≤ (q : ℝ) ^ n * ‖x - c‖ := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx, ?_⟩
      simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 := key _ ih.1
      have h2 : ‖T (T^[n] x) - c‖ ≤ (q : ℝ) ^ (n + 1) * ‖x - c‖ := by
        calc _ ≤ q * ‖T^[n] x - c‖ := h1
          _ ≤ q * ((q : ℝ) ^ n * ‖x - c‖) := mul_le_mul_of_nonneg_left ih.2 q.2
          _ = _ := by ring
      refine ⟨?_, h2⟩
      have h3 := ih.1
      rw [Metric.mem_closedBall, dist_eq_norm] at h3 ⊢
      calc _ ≤ q * ‖T^[n] x - c‖ := h1
        _ ≤ 1 * ‖T^[n] x - c‖ := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg _)
        _ ≤ r := by linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => (q : ℝ) ^ n * ‖x - c‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q.2 hq1).mul_const ‖x - c‖
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hit n).2) hlim
