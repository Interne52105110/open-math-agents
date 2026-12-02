import OMAStatements.S_mo_303349
import Mathlib

/-!
Take the function sending the point `(z ^ 2, z ^ 3)` of the cusp to `z`, written as the quotient
of the second coordinate by the first (with value zero at the origin). Away from the origin it is
the restriction of the holomorphic quotient, and its norm is the square root of the norm of the
first coordinate, which gives continuity at the origin. If it extended holomorphically near the
origin, composing with the parametrisation would give a function with derivative zero at zero
that agrees with the identity near zero, which is absurd.
-/

private lemma mo_303349_key (z : ℂ) : z ^ 3 / z ^ 2 = z := by
  by_cases hz : z = 0
  · rw [hz]
    simp
  · rw [div_eq_iff (pow_ne_zero 2 hz)]
    ring

open OMA.S_mo_303349 in
theorem OMA.solution : type_of% @OMA.S_mo_303349.main := by
  have hnorm : ∀ q : Cusp,
      ‖(q : ℂ × ℂ).2 / (q : ℂ × ℂ).1‖ = Real.sqrt ‖(q : ℂ × ℂ).1‖ := by
    rintro ⟨_, w, rfl⟩
    show ‖w ^ 3 / w ^ 2‖ = Real.sqrt ‖w ^ 2‖
    rw [mo_303349_key w, norm_pow, Real.sqrt_sq (norm_nonneg w)]
  refine ⟨fun p => (p : ℂ × ℂ).2 / (p : ℂ × ℂ).1, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨z, hz⟩ := p.2
    by_cases hz0 : z = 0
    · have hp0 : (p : ℂ × ℂ).1 = 0 := by
        rw [← hz, hz0]
        show (0 : ℂ) ^ 2 = 0
        simp
      have hc : Continuous (fun q : Cusp => Real.sqrt ‖(q : ℂ × ℂ).1‖) :=
        Real.continuous_sqrt.comp
          (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
      have h := hc.tendsto p
      simp only [hp0, norm_zero, Real.sqrt_zero] at h
      have hfun : (fun q : Cusp => ‖(q : ℂ × ℂ).2 / (q : ℂ × ℂ).1‖) =
          fun q : Cusp => Real.sqrt ‖(q : ℂ × ℂ).1‖ := funext hnorm
      rw [← hfun] at h
      have h' := tendsto_zero_iff_norm_tendsto_zero.mpr h
      have hfp : (p : ℂ × ℂ).2 / (p : ℂ × ℂ).1 = 0 := by rw [hp0, div_zero]
      show Filter.Tendsto (fun q : Cusp => (q : ℂ × ℂ).2 / (q : ℂ × ℂ).1) (nhds p)
        (nhds ((p : ℂ × ℂ).2 / (p : ℂ × ℂ).1))
      rw [hfp]
      exact h'
    · have hne : (p : ℂ × ℂ).1 ≠ 0 := by
        rw [← hz]
        exact pow_ne_zero 2 hz0
      have h1 : ContinuousAt (fun q : Cusp => (q : ℂ × ℂ).2) p :=
        (continuous_snd.comp continuous_subtype_val).continuousAt
      have h2 : ContinuousAt (fun q : Cusp => (q : ℂ × ℂ).1) p :=
        (continuous_fst.comp continuous_subtype_val).continuousAt
      exact h1.div h2 hne
  · intro p hp
    obtain ⟨z, hz⟩ := p.2
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply hp
      apply Subtype.ext
      rw [← hz]
      show ((0 : ℂ) ^ 2, (0 : ℂ) ^ 3) = ((0 : ℂ), (0 : ℂ))
      simp
    refine ⟨{q : ℂ × ℂ | q.1 ≠ 0}, fun q => q.2 / q.1, ?_, ?_, ?_, fun q _ => rfl⟩
    · exact isOpen_ne_fun continuous_fst continuous_const
    · show (p : ℂ × ℂ).1 ≠ 0
      rw [← hz]
      exact pow_ne_zero 2 hz0
    · have hdiff : DifferentiableOn ℂ ((Prod.snd : ℂ × ℂ → ℂ) * (Prod.fst : ℂ × ℂ → ℂ)⁻¹)
          {q : ℂ × ℂ | q.1 ≠ 0} :=
        differentiableOn_snd.mul (differentiableOn_fst.inv fun q hq => hq)
      intro q hq
      exact (hdiff q hq).congr (fun x _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
  · rintro ⟨U, F, hU, h0, hF, hFf⟩
    have h0' : ((0 : ℂ), (0 : ℂ)) ∈ U := h0
    have hd : HasFDerivAt F (fderiv ℂ F (0, 0)) ((0 : ℂ), (0 : ℂ)) :=
      (hF.differentiableAt (hU.mem_nhds h0')).hasFDerivAt
    have hg : HasDerivAt (fun z : ℂ => ((z ^ 2, z ^ 3) : ℂ × ℂ)) ((0 : ℂ), (0 : ℂ)) 0 := by
      have h := (hasDerivAt_pow 2 (0 : ℂ)).prodMk (hasDerivAt_pow 3 (0 : ℂ))
      simpa using h
    have e0 : (fun z : ℂ => ((z ^ 2, z ^ 3) : ℂ × ℂ)) 0 = ((0 : ℂ), (0 : ℂ)) := by
      show ((0 : ℂ) ^ 2, (0 : ℂ) ^ 3) = ((0 : ℂ), (0 : ℂ))
      simp
    have hd' : HasFDerivAt F (fderiv ℂ F (0, 0))
        ((fun z : ℂ => ((z ^ 2, z ^ 3) : ℂ × ℂ)) 0) := by
      rw [e0]
      exact hd
    have hcomp := hd'.comp_hasDerivAt (0 : ℂ) hg
    have hzero : (fderiv ℂ F (0, 0)) ((0 : ℂ), (0 : ℂ)) = 0 := by
      rw [Prod.mk_zero_zero, map_zero]
    rw [hzero] at hcomp
    have hev : (F ∘ fun z : ℂ => ((z ^ 2, z ^ 3) : ℂ × ℂ)) =ᶠ[nhds 0] id := by
      have hcont : ContinuousAt (fun z : ℂ => ((z ^ 2, z ^ 3) : ℂ × ℂ)) 0 := hg.continuousAt
      have hmem : U ∈ nhds ((fun z : ℂ => ((z ^ 2, z ^ 3) : ℂ × ℂ)) 0) := by
        rw [e0]
        exact hU.mem_nhds h0'
      filter_upwards [hcont hmem] with z hz
      show F (z ^ 2, z ^ 3) = z
      exact (hFf ⟨(z ^ 2, z ^ 3), z, rfl⟩ hz).trans (mo_303349_key z)
    have h1 : HasDerivAt id (0 : ℂ) (0 : ℂ) := hcomp.congr_of_eventuallyEq hev.symm
    have h2 := (hasDerivAt_id (0 : ℂ)).unique h1
    exact one_ne_zero h2
