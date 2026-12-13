import OMAStatements.S_mo_492260
import Mathlib

/-!
Maximize u divided by the exponential on the compact time interval.
Integrating the exponential majorant forces this maximum to vanish.
Apply the same estimate to each stopped squared distance.
-/

open MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_492260.main := by
  have aux (T C : ℝ) (u : ℝ → ℝ) (hT : 0 ≤ T) (hc : 0 ≤ C)
      (hu : ContinuousOn u (Set.Icc 0 T)) (hn : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t)
      (hi : ∀ t ∈ Set.Icc 0 T, u t ≤ C * ∫ s in (0 : ℝ)..t, u s)
      (t : ℝ) (ht : t ∈ Set.Icc 0 T) : u t = 0 := by
    obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT)
      (hu.div (show ContinuousOn (fun s => Real.exp (C*s)) (Set.Icc 0 T) by fun_prop)
        (fun s _ => (Real.exp_pos _).ne'))
    let m := u x / Real.exp (C*x)
    have bound (s : ℝ) (hs : s ∈ Set.Icc 0 T) : u s ≤ m * Real.exp (C*s) :=
      (div_le_iff₀ (Real.exp_pos _)).mp (hm hs)
    have sub : Set.uIcc 0 x ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le hx.1]
      exact Set.Icc_subset_Icc le_rfl hx.2
    have hu' := (hu.mono sub).intervalIntegrable (μ := volume)
    have hv : IntervalIntegrable (fun s => C * (m * Real.exp (C*s))) volume 0 x :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have he : (∫ s in (0 : ℝ)..x, C * (m * Real.exp (C*s))) =
        m * Real.exp (C*x) - m * Real.exp (C*0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => m * Real.exp (C*s)) _ hv
      intro s _
      rw [show C * (m * Real.exp (C*s)) = m * (Real.exp (C*s) * (C*1)) by ring]
      exact ((hasDerivAt_id' s).const_mul C).exp.const_mul m
    have hm' := hi x hx
    rw [← intervalIntegral.integral_const_mul] at hm'
    have h := hm'.trans (intervalIntegral.integral_mono_on hx.1 (hu'.const_mul C) hv
      (fun s hs => mul_le_mul_of_nonneg_left (bound s ⟨hs.1, hs.2.trans hx.2⟩) hc))
    rw [he, mul_zero, Real.exp_zero, mul_one] at h
    have eq : m * Real.exp (C*x) = u x := div_mul_cancel₀ _ (Real.exp_pos _).ne'
    have hm0 : m ≤ 0 := by linarith
    exact le_antisymm ((bound t ht).trans (mul_nonpos_of_nonpos_of_nonneg hm0
      (Real.exp_pos _).le)) (hn t ht)
  refine ⟨aux, ?_, ?_⟩
  · intro E X Y τ h he t ht
    obtain ⟨n, hn⟩ := (h.eventually (eventually_ge_atTop t)).exists
    simpa only [min_eq_left hn] using he n t ht
  · intro Ω E _ _ μ T L X Y τ ht hl hc hi R
    exact aux T (L R) _ ht (hl R) (hc R)
      (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) (hi R)
