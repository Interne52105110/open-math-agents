import OMAStatements.S_mo_340268
import Mathlib

/-!
f is the upper hemisphere graph x ↦ (x, √(1 - |x|²)) and g the lower one. Along an isotopy H
rel boundary from f, the last coordinate of H t 0 goes from 1 to a value ≤ 0, so by the
intermediate value theorem it vanishes at some t; then H t 0 is a boundary value f b = H t b
with b on the unit sphere, contradicting injectivity of H t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_340268.main := by
  intro m
  have hQc : Continuous (OMA.S_mo_340268.q m) := by
    show Continuous fun x : Fin (m+1) → ℝ => ∑ i, x i ^ 2
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hQ0 : OMA.S_mo_340268.q m 0 = 0 := by simp [OMA.S_mo_340268.q]
  have hp : ∀ x : OMA.S_mo_340268.B m, OMA.S_mo_340268.q m x.val
      + Real.sqrt (1 - OMA.S_mo_340268.q m x.val) ^ 2 = 1 := by
    intro x
    rw [Real.sq_sqrt (sub_nonneg.mpr x.2)]
    ring
  have hn : ∀ x : OMA.S_mo_340268.B m, OMA.S_mo_340268.q m x.val
      + (-Real.sqrt (1 - OMA.S_mo_340268.q m x.val)) ^ 2 = 1 := by
    intro x
    rw [neg_sq]
    exact hp x
  have hs : Continuous fun x : OMA.S_mo_340268.B m =>
      Real.sqrt (1 - OMA.S_mo_340268.q m x.val) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hQc.comp continuous_subtype_val))
  refine ⟨fun x => ⟨(x.val, Real.sqrt (1 - OMA.S_mo_340268.q m x.val)), hp x⟩,
    fun x => ⟨(x.val, -Real.sqrt (1 - OMA.S_mo_340268.q m x.val)), hn x⟩,
    (continuous_subtype_val.prodMk hs).subtype_mk _, ?_,
    (continuous_subtype_val.prodMk hs.neg).subtype_mk _, ?_, ?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (congrArg (fun p : OMA.S_mo_340268.C m => p.val.1) hxy)
  · intro x y hxy
    exact Subtype.ext (congrArg (fun p : OMA.S_mo_340268.C m => p.val.1) hxy)
  · intro x hx
    apply Subtype.ext
    refine Prod.ext rfl ?_
    show Real.sqrt (1 - OMA.S_mo_340268.q m x.val) = -Real.sqrt (1 - OMA.S_mo_340268.q m x.val)
    rw [hx, sub_self, Real.sqrt_zero, neg_zero]
  · rintro ⟨H, hc, hinj, h0, h1, hfix⟩
    let o : OMA.S_mo_340268.B m := ⟨0, by rw [hQ0]; exact zero_le_one⟩
    have hφc : Continuous fun t : ℝ => (H t o).val.2 :=
      continuous_snd.comp (continuous_subtype_val.comp
        (hc.comp (continuous_id.prodMk continuous_const)))
    have hφ0 : (H 0 o).val.2 = 1 := by
      rw [h0 o]
      show Real.sqrt (1 - OMA.S_mo_340268.q m 0) = 1
      rw [hQ0, sub_zero, Real.sqrt_one]
    have hφ1 : (H 1 o).val.2 ≤ 0 := by
      obtain ⟨y, hy⟩ := (Set.ext_iff.mp h1 (H 1 o)).mp (Set.mem_range_self o)
      rw [← hy]
      exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    have hφ0' : (0 : ℝ) ≤ (H 0 o).val.2 := by
      rw [hφ0]
      exact zero_le_one
    obtain ⟨t, ht, hφt⟩ :=
      intermediate_value_Icc' zero_le_one hφc.continuousOn ⟨hφ1, hφ0'⟩
    have hφt' : (H t o).val.2 = 0 := hφt
    have hP : OMA.S_mo_340268.q m (H t o).val.1 + (H t o).val.2 ^ 2 = 1 := (H t o).property
    rw [hφt', zero_pow two_ne_zero, add_zero] at hP
    let b : OMA.S_mo_340268.B m := ⟨(H t o).val.1, le_of_eq hP⟩
    have hb : H t b = H t o := by
      rw [hfix t ht b hP]
      apply Subtype.ext
      refine Prod.ext rfl ?_
      show Real.sqrt (1 - OMA.S_mo_340268.q m (H t o).val.1) = (H t o).val.2
      rw [hP, sub_self, Real.sqrt_zero, hφt']
    have hbo : b = o := hinj t ht hb
    have h2 := congrArg (OMA.S_mo_340268.q m) (congrArg Subtype.val hbo)
    have h3 : OMA.S_mo_340268.q m (H t o).val.1 = OMA.S_mo_340268.q m 0 := h2
    rw [hP, hQ0] at h3
    exact one_ne_zero h3
