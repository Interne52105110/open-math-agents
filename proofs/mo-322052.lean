import OMAStatements.S_mo_322052
import Mathlib

/-!
Integrate the time derivative on a rectangle in both orders.
A uniform bound on the error controls the integral by the length times that bound.
-/

open MeasureTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_322052.main := by
  intro L u ux uxx ut gR gL hl hu ht hxx _ _ hd hx he h0 hb
  have H (t : ℝ) : (∫ x in (0 : ℝ)..L, u t x) = ∫ s in (0 : ℝ)..t, (gR s - gL s) := by
    have hi : IntegrableOn (Function.uncurry ut) (uIoc 0 t ×ˢ uIoc 0 L) := by
      apply IntegrableOn.mono_set (ht.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc))
      exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have h₁ (x : ℝ) : (∫ s in (0 : ℝ)..t, ut s x) = u t x := by
      have c : Continuous (fun s => ut s x) := ht.comp (continuous_id.prodMk continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => u s x) (fun s _ => hd s x) (c.intervalIntegrable _ _), h0, sub_zero]
    have h₂ (s : ℝ) : (∫ x in (0 : ℝ)..L, ut s x) = gR s - gL s := by
      simp_rw [he]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ux s)
        (fun x _ => hx s x) ((hxx s).intervalIntegrable _ _), (hb s).1, (hb s).2]
    have h := intervalIntegral_intervalIntegral_swap hi
    simp_rw [h₁, h₂] at h
    exact h.symm
  have bound (f : ℝ → ℝ) (C : ℝ) (h : ∀ x ∈ Icc 0 L, |f x| ≤ C) :
      |∫ x in (0 : ℝ)..L, f x| ≤ C * L := by
    rw [← Real.norm_eq_abs]
    have h' := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := 0) (b := L) (C := C) (by
        rw [uIoc_of_le hl.le]
        intro x hx'
        exact h x (Ioc_subset_Icc_self hx'))
    simpa [abs_of_pos hl] using h'
  refine ⟨H, ?_, ?_⟩
  · intro C h t hT
    rw [← H]
    exact bound _ _ (h t hT)
  · intro c h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨T, hT⟩ := h (ε / 2 / L) (by positivity)
    filter_upwards [eventually_ge_atTop T] with t ht'
    have hc : Continuous (u t) := hu.comp (continuous_const.prodMk continuous_id)
    have h' := bound (fun x => u t x - c) _ (hT t ht')
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm L c, H, div_mul_cancel₀ _ hl.ne'] at h'
    rw [Real.dist_eq]
    exact h'.trans_lt (half_lt_self hε)
