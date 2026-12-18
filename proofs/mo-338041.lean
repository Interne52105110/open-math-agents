import OMAStatements.S_mo_338041
import Mathlib

/-!
Take a point `p` of the compact surface farthest from the origin. Along each coordinate curve
`c` through `p`, the function `t ↦ ⟪c t, c t⟫` has a local maximum at `0`, so its first
derivative vanishes and its second derivative is not positive (otherwise the second derivative
test makes it locally constant, forcing the second derivative to be zero). This gives
`⟪u, p⟫ = ⟪v, p⟫ = 0` and `⟪a', p⟫ + 1 ≤ 0`, `⟪b', p⟫ + 1 ≤ 0`, while `a' + b'` lies in the
span of `u, v`, so `⟪a' + b', p⟫ = 0`: a contradiction.
-/

open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_338041.main := by
  rintro ⟨s, hne, hcomp, hH⟩
  have key : ∀ c : ℝ → OMA.S_mo_338041.Space,
      (∀ᶠ t in nhds 0, HasDerivAt c (deriv c t) t) → DifferentiableAt ℝ (deriv c) 0 →
      IsLocalMax (fun t => ⟪c t, c t⟫) 0 →
      ⟪deriv c 0, c 0⟫ = 0 ∧ ⟪deriv (deriv c) 0, c 0⟫ + ⟪deriv c 0, deriv c 0⟫ ≤ 0 := by
    intro c hd hd2 hmax
    have hg : ∀ᶠ t in nhds 0, HasDerivAt (fun t => ⟪c t, c t⟫)
        (⟪c t, deriv c t⟫ + ⟪deriv c t, c t⟫) t :=
      hd.mono fun t ht => HasDerivAt.inner ℝ ht ht
    have hdg : deriv (fun t => ⟪c t, c t⟫) =ᶠ[nhds 0]
        fun t => ⟪c t, deriv c t⟫ + ⟪deriv c t, c t⟫ := hg.mono fun t ht => ht.deriv
    have hc0 : HasDerivAt c (deriv c 0) 0 := hd.self_of_nhds
    have hh : HasDerivAt (fun t => ⟪c t, deriv c t⟫ + ⟪deriv c t, c t⟫)
        ((⟪c 0, deriv (deriv c) 0⟫ + ⟪deriv c 0, deriv c 0⟫) +
          (⟪deriv c 0, deriv c 0⟫ + ⟪deriv (deriv c) 0, c 0⟫)) 0 :=
      (HasDerivAt.inner ℝ hc0 hd2.hasDerivAt).add (HasDerivAt.inner ℝ hd2.hasDerivAt hc0)
    have h1 : ⟪c 0, deriv c 0⟫ + ⟪deriv c 0, c 0⟫ = 0 :=
      hdg.self_of_nhds.symm.trans hmax.deriv_eq_zero
    have hcomm1 := real_inner_comm (c 0) (deriv c 0)
    refine ⟨by linarith, ?_⟩
    by_contra hneg
    rw [not_le] at hneg
    have e := hdg.deriv_eq.trans hh.deriv
    have hcomm2 := real_inner_comm (c 0) (deriv (deriv c) 0)
    have hdd : deriv (deriv (fun t => ⟪c t, c t⟫)) 0 > 0 := by
      rw [e]
      linarith
    have hmin : IsLocalMin (fun t => ⟪c t, c t⟫) 0 :=
      isLocalMin_of_deriv_deriv_pos hdd hmax.deriv_eq_zero hg.self_of_nhds.continuousAt
    have hmax' : ∀ᶠ t in nhds (0 : ℝ), ⟪c t, c t⟫ ≤ ⟪c 0, c 0⟫ := hmax
    have hmin' : ∀ᶠ t in nhds (0 : ℝ), ⟪c 0, c 0⟫ ≤ ⟪c t, c t⟫ := hmin
    have heq : (fun t => ⟪c t, c t⟫) =ᶠ[nhds 0] fun _ => ⟪c 0, c 0⟫ :=
      (hmax'.and hmin').mono fun t ht => le_antisymm ht.1 ht.2
    have h0 : deriv (deriv (fun t => ⟪c t, c t⟫)) 0 = 0 := by
      rw [heq.deriv.deriv_eq]
      simp
    linarith
  obtain ⟨p, hps, hpmax⟩ := hcomp.exists_isMaxOn hne (f := fun x => ⟪x, x⟫)
    (continuous_id.inner continuous_id).continuousOn
  obtain ⟨U, V, X, hU, h0U, -, -, hX0, -, himg, hC, -, hu, hv, -, a, b, hab⟩ := hH p hps
  have hCa : ∀ z ∈ U, ContDiffAt ℝ 2 X z := fun z hz => hC.contDiffAt (hU.mem_nhds hz)
  have curve : ∀ φ : ℝ → ℝ × ℝ, ContDiff ℝ 2 φ → φ 0 = (0, 0) →
      ⟪deriv (X ∘ φ) 0, p⟫ = 0 ∧
        ⟪deriv (deriv (X ∘ φ)) 0, p⟫ + ⟪deriv (X ∘ φ) 0, deriv (X ∘ φ) 0⟫ ≤ 0 := by
    intro φ hφ hφ0
    have hpre : φ ⁻¹' U ∈ nhds (0 : ℝ) :=
      hφ.continuous.continuousAt.preimage_mem_nhds (by rw [hφ0]; exact hU.mem_nhds h0U)
    have hcd : ∀ t ∈ φ ⁻¹' U, ContDiffAt ℝ 2 (X ∘ φ) t :=
      fun t ht => (hCa _ ht).comp t hφ.contDiffAt
    have hcd0 := hcd 0 (mem_of_mem_nhds hpre)
    have hp : p = (X ∘ φ) 0 := by
      show p = X (φ 0)
      rw [hφ0, hX0]
    rw [hp]
    apply key
    · exact Filter.eventually_of_mem hpre fun t ht =>
        ((hcd t ht).differentiableAt two_ne_zero).hasDerivAt
    · have h1 := (hcd0.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero
      exact h1.clm_apply (differentiableAt_const 1)
    · refine Filter.eventually_of_mem hpre fun t ht => ?_
      have hm : X (φ t) ∈ X '' U := Set.mem_image_of_mem X ht
      rw [himg] at hm
      have := (isMaxOn_iff.mp hpmax) _ hm.1
      rw [hp] at this
      exact this
  have e1 : OMA.S_mo_338041.firstCurve X = X ∘ fun t => (t, 0) := rfl
  have e2 : OMA.S_mo_338041.secondCurve X = X ∘ fun t => (0, t) := rfl
  obtain ⟨h1a, h1b⟩ := curve (fun t => (t, 0)) (contDiff_id.prodMk contDiff_const) rfl
  obtain ⟨h2a, h2b⟩ := curve (fun t => (0, t)) (contDiff_const.prodMk contDiff_id) rfl
  rw [← e1] at h1a h1b
  rw [← e2] at h2a h2b
  have hab' := congrArg (fun w => ⟪w, p⟫) hab
  simp only [inner_add_left, real_inner_smul_left] at hab'
  rw [h1a, h2a] at hab'
  rw [real_inner_self_eq_norm_sq, hu] at h1b
  rw [real_inner_self_eq_norm_sq, hv] at h2b
  linarith
