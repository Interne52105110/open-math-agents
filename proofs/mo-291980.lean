import OMAStatements.S_mo_291980
import Mathlib

/-!
The shear (x, y) ↦ (x, y + |x|) is a homeomorphism sending the x-axis onto the graph of |x|.
A smooth diffeomorphism cannot do this: the curve t ↦ h (t, 0) passes through (0, 0) at some t₀
with a nonzero velocity v (h has an invertible derivative), its second coordinate is ≥ 0 so
v.2 = 0, and then the first coordinate, whose absolute value is the second one, is o(t - t₀),
so v.1 = 0 as well, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291980.main := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => (p.1, p.2 + (|p.1|))
      invFun := fun p => (p.1, p.2 - (|p.1|))
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_fst.prodMk (continuous_snd.add continuous_fst.abs)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst.abs) }
  refine ⟨⟨e, ?_⟩, ?_⟩
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change p.2 + |p.1| = |p.1|
      rw [show p.2 = 0 from hp, zero_add]
    · intro hq
      refine ⟨(q.1, 0), rfl, ?_⟩
      change ((q.1, 0 + |q.1|) : ℝ × ℝ) = q
      rw [zero_add, ← show q.2 = |q.1| from hq]
  · rintro ⟨h, hh, hhs, him⟩
    have hmem : ((0 : ℝ), (0 : ℝ)) ∈ h '' {p : ℝ × ℝ | p.2 = 0} := by
      rw [him]
      exact abs_zero.symm
    obtain ⟨⟨t₀, s⟩, hs, hp⟩ := hmem
    have hs' : s = 0 := hs
    subst hs'
    have h0 : h (t₀, 0) = (0, 0) := hp
    have hgraph : ∀ t : ℝ, (h (t, 0)).2 = |(h (t, 0)).1| := by
      intro t
      have : h (t, 0) ∈ {p : ℝ × ℝ | p.2 = |p.1|} := by
        rw [← him]
        exact ⟨(t, 0), rfl, rfl⟩
      exact this
    have hd : Differentiable ℝ h := hh.differentiable (by simp)
    have hds : Differentiable ℝ h.symm := hhs.differentiable (by simp)
    have hc : HasDerivAt (fun t : ℝ => ((t, (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ 0)
    have hγ : HasDerivAt (fun t : ℝ => h (t, 0)) (fderiv ℝ h (t₀, 0) (1, 0)) t₀ :=
      (hd (t₀, 0)).hasFDerivAt.comp_hasDerivAt t₀ hc
    have hcomp : (fderiv ℝ h.symm (h (t₀, 0))).comp (fderiv ℝ h (t₀, 0)) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      have h1 : HasFDerivAt (h.symm ∘ h)
          ((fderiv ℝ h.symm (h (t₀, 0))).comp (fderiv ℝ h (t₀, 0))) (t₀, 0) :=
        (hds (h (t₀, 0))).hasFDerivAt.comp (t₀, 0) (hd (t₀, 0)).hasFDerivAt
      have h2 : (h.symm ∘ h) = id := funext fun q => h.symm_apply_apply q
      rw [h2] at h1
      exact h1.unique (hasFDerivAt_id _)
    have hv : fderiv ℝ h (t₀, 0) (1, 0) ≠ 0 := by
      intro hv0
      have := congrArg (fun f => f ((1 : ℝ), (0 : ℝ))) hcomp
      simp [hv0, Prod.ext_iff] at this
    have hγ1 : HasDerivAt (fun t : ℝ => (h (t, 0)).1) (fderiv ℝ h (t₀, 0) (1, 0)).1 t₀ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hγ
    have hγ2 : HasDerivAt (fun t : ℝ => (h (t, 0)).2) (fderiv ℝ h (t₀, 0) (1, 0)).2 t₀ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hγ
    have hmin : IsLocalMin (fun t : ℝ => (h (t, 0)).2) t₀ :=
      Filter.Eventually.of_forall fun t => by
        show (h (t₀, 0)).2 ≤ (h (t, 0)).2
        rw [h0, hgraph t]
        exact abs_nonneg _
    have hv2 := hmin.hasDerivAt_eq_zero hγ2
    rw [hv2] at hγ2
    have ho2 := hasDerivAt_iff_isLittleO.mp hγ2
    have ho1 : (fun t : ℝ => (h (t, 0)).1 - (h (t₀, 0)).1 - (t - t₀) • (0 : ℝ)) =o[nhds t₀]
        fun t => t - t₀ := by
      rw [← Asymptotics.isLittleO_norm_left]
      refine ho2.congr_left fun t => ?_
      rw [h0, hgraph t]
      simp
    have hv1 := hγ1.unique (hasDerivAt_iff_isLittleO.mpr ho1)
    exact hv (Prod.ext hv1 hv2)
