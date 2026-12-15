import OMAStatements.S_mo_430482
import Mathlib

/-!
For the zero coefficient, the mean value theorem forces evaluation at zero.
Continuous peaks with value one there converge almost everywhere to zero,
contradicting dominated convergence against the integrable kernel.
-/

open OMA.S_mo_430482 MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430482.main) := by
  intro h
  obtain ⟨K, hk⟩ := h (fun _ => 0) contDiff_const
  have eval (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
      Integrable (fun y => f y * K 0 y) ∧ (∫ y, f y * K 0 y) = f 0 := by
    obtain ⟨u, ⟨hi, hc, hd⟩, hu⟩ := hk f hf ⟨1, hb⟩
    have ct : ContinuousOn (fun t => u t 0) (Set.Icc (0 : ℝ) 1) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht, Set.mem_univ _⟩)
    have der : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => u s 0) (0 : ℝ) t := by
      intro t ht
      simpa only [zero_mul] using (hd t ht).2 0
    obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope (fun t => u t 0)
      (fun _ => 0) zero_lt_one ct der
    refine ⟨(hu 0).1, ?_⟩
    rw [← (hu 0).2, ← hi 0]
    simp only [sub_zero, div_one] at he
    exact sub_eq_zero.mp he.symm
  have ki : Integrable (K 0) := by
    simpa using (eval (fun _ => 1) continuous_const (by simp)).1
  let g := fun x : ℝ => (1 + |x|)⁻¹
  have gc : Continuous g := by
    unfold g
    exact (continuous_const.add continuous_id.abs).inv₀ (fun x => by
      change 1 + |x| ≠ 0
      positivity)
  have gb (x : ℝ) : |g x| ≤ 1 := by
    unfold g
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp)
  have ev (n : ℕ) := eval (fun x => g x ^ n) (gc.pow n) (fun x => by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (gb x))
  have lim : Tendsto (fun n : ℕ => ∫ y, g y ^ n * K 0 y) atTop (nhds (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n y => g y ^ n * K 0 y)
      (f := fun _ => 0) (fun y => ‖K 0 y‖) (fun n => (ev n).1.aestronglyMeasurable)
      ki.norm ?_ ?_
    · intro n
      exact Eventually.of_forall fun y => by
        rw [norm_mul, norm_pow, Real.norm_eq_abs (g y)]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (gb y))
    · have ae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [ae] with x hx
      have gx : g x < 1 := by
        unfold g
        apply inv_lt_one_of_one_lt₀
        linarith [abs_pos.mpr hx]
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ g x by unfold g; positivity) gx).mul
          (tendsto_const_nhds (x := K 0 x))
  have one (n : ℕ) : (∫ y, g y ^ n * K 0 y) = 1 := by
    rw [(ev n).2]
    simp [g]
  simp only [one, integral_zero] at lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)
