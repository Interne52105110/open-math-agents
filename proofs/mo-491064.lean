import OMAStatements.S_mo_491064
import Mathlib

/-!
On a smaller disc of radius r the kernel and its derivative are bounded
by the reciprocal of 1-r and its square. Apply dominated differentiation.
-/

open OMA.S_mo_491064 MeasureTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_491064.main := by
  intro f hf z hz
  change ‖z‖ < 1 at hz
  obtain ⟨r, hr, h1⟩ := exists_between hz
  let μ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  change Integrable f μ at hf
  let u := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))
  have hu : Continuous u := by unfold u; fun_prop
  have hn (t : ℝ) : ‖u t‖ = 1 := by simp [u, Complex.norm_exp]
  let F := fun (x : ℂ) (t : ℝ) => f t / (u t - x) * (Complex.I * u t)
  let D := fun (x : ℂ) (t : ℝ) => f t / (u t - x)^2 * (Complex.I * u t)
  have low (x : ℂ) (hx : ‖x‖ < r) (t : ℝ) : 1 - r ≤ ‖u t - x‖ := by
    linarith [norm_sub_norm_le (u t) x, hn t]
  have hp : 0 < 1 - r := sub_pos.mpr h1
  have hm (x : ℂ) : AEStronglyMeasurable (F x) μ :=
    ((hf.aemeasurable.div (hu.sub continuous_const).aemeasurable).mul
      (continuous_const.mul hu).aemeasurable).aestronglyMeasurable
  have hd : AEStronglyMeasurable (D z) μ :=
    ((hf.aemeasurable.div ((hu.sub continuous_const).pow 2).aemeasurable).mul
      (continuous_const.mul hu).aemeasurable).aestronglyMeasurable
  have hi : Integrable (F z) μ := by
    apply (hf.norm.div_const (1 - r)).mono' (hm z)
    exact Filter.Eventually.of_forall fun t => by
      simp only [F, norm_mul, norm_div, Complex.norm_I, hn, mul_one]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hp (low z hr t)
  have hs : {x : ℂ | ‖x‖ < r} ∈ 𝓝 z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hr
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) hs (Filter.Eventually.of_forall hm) hi hd
    (Filter.Eventually.of_forall fun t x hx => by
      simp only [D, norm_mul, norm_div, norm_pow, Complex.norm_I, hn, mul_one]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hp)
        (pow_le_pow_left₀ hp.le (low x hx t) 2))
    (hf.norm.div_const ((1 - r)^2))
    (Filter.Eventually.of_forall fun t x hx => by
      have ne : u t - x ≠ 0 := norm_pos_iff.mp (hp.trans_le (low x hx t))
      simpa only [F, D, zero_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add, zero_add]
        using (((hasDerivAt_const x (f t)).fun_div
          ((hasDerivAt_id' x).const_sub (u t)) ne).mul_const (Complex.I * u t)))
  unfold cauchyTransform
  simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact (h.2.differentiableAt.const_mul _).differentiableWithinAt
