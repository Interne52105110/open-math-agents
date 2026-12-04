import OMAStatements.S_mo_419901
import Mathlib

/-!
By the manifold chain rule, `g t = rho (γ t)` has derivative `g1 t = lie X rho (γ t)` near `0`,
and `g1` has derivative `lie X (lie X rho) (γ 0) < 0` at `0`. Since `g1 0 = 0`, the slope of `g1`
at `0` is negative near `0`, so `g1 < 0` just right of `0` and `g1 > 0` just left of `0`.
Hence `g` strictly decreases on `[0, t]` and strictly increases on `[t, 0]`, and `g 0 = 0`.
-/

open scoped Manifold Topology in
theorem OMA.solution : type_of% @OMA.S_mo_419901.main := by
  intro E _ _ P _ _ _ X rho γ h hlie hr0 hl0 hc
  have key : ∀ (f : P → ℝ) (t : ℝ), MDiffAt f (γ t) → MDiffAt γ t →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 = X (γ t) →
      HasDerivAt (fun s => f (γ s)) (OMA.S_mo_419901.lie X f (γ t)) t := by
    intro f t hf hγ hd
    have hcomp : MDiffAt (f ∘ γ) t := MDifferentiableAt.comp t hf hγ
    have hdiff : DifferentiableAt ℝ (f ∘ γ) t := mdifferentiableAt_iff_differentiableAt.mp hcomp
    have h1 := mfderiv_comp_apply t hf hγ 1
    rw [hd, mfderiv_eq_fderiv] at h1
    have h2 := hdiff.hasFDerivAt.hasDerivAt
    convert h2 using 1
    · rfl
    · exact h1.symm
  have h0 := h.self_of_nhds
  have hB : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => rho (γ s))
      (OMA.S_mo_419901.lie X rho (γ t)) t :=
    h.mono fun t ht => key rho t ht.2.2 ht.1 ht.2.1
  have h2 := key (OMA.S_mo_419901.lie X rho) 0 hlie h0.1 h0.2.1
  have hA := (hasDerivAt_iff_tendsto_slope.mp h2).eventually_lt_const hc
  rw [eventually_nhdsWithin_iff] at hA
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp (hA.and hB)
  have hQ : ∀ s : ℝ, |s| < ε → (s ≠ 0 → OMA.S_mo_419901.lie X rho (γ s) / s < 0) ∧
      HasDerivAt (fun s => rho (γ s)) (OMA.S_mo_419901.lie X rho (γ s)) s := by
    intro s hs
    have hd : dist s 0 < ε := by rw [Real.dist_eq, sub_zero]; exact hs
    refine ⟨fun hs0 => ?_, (hP hd).2⟩
    have := (hP hd).1 hs0
    simp only [slope_def_field, hl0, sub_zero] at this
    exact this
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun t ht htne => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have hte := abs_lt.mp ht
  show rho (γ t) < 0
  rw [← hr0]
  rcases lt_or_gt_of_ne htne with htn | htp
  · have hmono : StrictMonoOn (fun s => rho (γ s)) (Set.Icc t 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t 0) ?_ ?_
      · intro s hs
        have hsa : |s| < ε := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact (hQ s hsa).2.continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hsa : |s| < ε := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [(hQ s hsa).2.deriv]
        have hq := (hQ s hsa).1 hs.2.ne
        by_contra hneg
        rw [not_lt] at hneg
        exact absurd hq (not_lt.mpr (div_nonneg_of_nonpos hneg hs.2.le))
    exact hmono (Set.left_mem_Icc.mpr htn.le) (Set.right_mem_Icc.mpr htn.le) htn
  · have hmono : StrictAntiOn (fun s => rho (γ s)) (Set.Icc 0 t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 t) ?_ ?_
      · intro s hs
        have hsa : |s| < ε := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact (hQ s hsa).2.continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hsa : |s| < ε := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [(hQ s hsa).2.deriv]
        have hq := (hQ s hsa).1 hs.1.ne'
        by_contra hneg
        rw [not_lt] at hneg
        exact absurd hq (not_lt.mpr (div_nonneg hneg hs.1.le))
    exact hmono (Set.left_mem_Icc.mpr htp.le) (Set.right_mem_Icc.mpr htp.le) htp
