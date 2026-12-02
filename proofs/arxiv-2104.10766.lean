import OMAStatements.S_arxiv_2104_10766
import Mathlib

/-!
Suppose `d = infDist z (σ b) > ‖a - b‖`. Then `z - w ≠ 0` on `σ b`, and by the continuous functional
calculus of the normal element `b`, `r = cfc (fun w => (z - w)⁻¹) b` is a two-sided inverse of
`z - b` with `‖r‖ ≤ 1 / d`. So `z - a = (z - b) * (1 - r * (a - b))` with `‖r * (a - b)‖ < 1`,
a product of two units, contradicting `z ∈ σ a`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_10766.main := by
  intro A _ a b _ z hz
  by_contra hcon
  have hlt : ‖a - b‖ < Metric.infDist z (spectrum ℂ b) := not_le.1 hcon
  have hd : 0 < Metric.infDist z (spectrum ℂ b) := (norm_nonneg _).trans_lt hlt
  have hdist : ∀ w ∈ spectrum ℂ b, Metric.infDist z (spectrum ℂ b) ≤ ‖z - w‖ := fun w hw => by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hw
  have hne : ∀ w ∈ spectrum ℂ b, z - w ≠ 0 := fun w hw h => by
    have := hdist w hw
    rw [h, norm_zero] at this
    linarith
  have hcont : ContinuousOn (fun w : ℂ => (z - w)⁻¹) (spectrum ℂ b) :=
    ContinuousOn.inv₀ (by fun_prop) hne
  have hc : cfc (fun w : ℂ => z - w) b = algebraMap ℂ A z - b := by
    rw [cfc_sub (fun _ : ℂ => z) (fun w : ℂ => w) b, cfc_const z b, cfc_id' ℂ b]
  have h1 : cfc (fun w : ℂ => (z - w)⁻¹) b * (algebraMap ℂ A z - b) = 1 := by
    calc _ = cfc (fun w : ℂ => (z - w)⁻¹ * (z - w)) b := by
          rw [cfc_mul _ _ b hcont (by fun_prop), hc]
      _ = cfc (fun _ : ℂ => (1 : ℂ)) b := cfc_congr (fun w hw => inv_mul_cancel₀ (hne w hw))
      _ = 1 := cfc_const_one ℂ b
  have h2 : (algebraMap ℂ A z - b) * cfc (fun w : ℂ => (z - w)⁻¹) b = 1 := by
    calc _ = cfc (fun w : ℂ => (z - w) * (z - w)⁻¹) b := by
          rw [cfc_mul _ _ b (by fun_prop) hcont, hc]
      _ = cfc (fun _ : ℂ => (1 : ℂ)) b := cfc_congr (fun w hw => mul_inv_cancel₀ (hne w hw))
      _ = 1 := cfc_const_one ℂ b
  have hr : ‖cfc (fun w : ℂ => (z - w)⁻¹) b‖ ≤ (Metric.infDist z (spectrum ℂ b))⁻¹ :=
    norm_cfc_le (inv_nonneg.2 hd.le) fun w hw => by
      rw [norm_inv]
      exact inv_anti₀ hd (hdist w hw)
  have hsmall : ‖cfc (fun w : ℂ => (z - w)⁻¹) b * (a - b)‖ < 1 :=
    calc _ ≤ ‖cfc (fun w : ℂ => (z - w)⁻¹) b‖ * ‖a - b‖ := norm_mul_le _ _
      _ ≤ (Metric.infDist z (spectrum ℂ b))⁻¹ * ‖a - b‖ :=
          mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ < (Metric.infDist z (spectrum ℂ b))⁻¹ * Metric.infDist z (spectrum ℂ b) :=
          mul_lt_mul_of_pos_left hlt (inv_pos.2 hd)
      _ = 1 := inv_mul_cancel₀ hd.ne'
  have hu : IsUnit (algebraMap ℂ A z - b) := ⟨⟨_, _, h2, h1⟩, rfl⟩
  have key : algebraMap ℂ A z - a =
      (algebraMap ℂ A z - b) * (1 - cfc (fun w : ℂ => (z - w)⁻¹) b * (a - b)) := by
    rw [mul_sub, mul_one, ← mul_assoc, h2, one_mul]
    abel
  apply spectrum.mem_iff.1 hz
  rw [key]
  exact hu.mul (isUnit_one_sub_of_norm_lt_one hsmall)
