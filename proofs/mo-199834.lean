import OMAStatements.S_mo_199834
import Mathlib

/-!
The first nine parts are direct computations. For the last one, the first coordinate of the
orbit of (I, 0) is entire and equals I + t for real t, so by the identity theorem it equals
I + t everywhere; at t = -2I its imaginary part is -1, contradicting membership in U.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_199834.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show IsOpen {p : ℂ × ℂ | 0 < p.1.im}
    exact isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  · intro r p hp
    show 0 < (p + ((r : ℂ), (0:ℂ))).1.im
    have hp' : 0 < p.1.im := hp
    simpa using hp'
  · intro p
    show p + (((0:ℝ) : ℂ), (0:ℂ)) = p
    simp
  · intro r s p
    show p + (((r + s : ℝ) : ℂ), (0:ℂ)) = (p + ((s : ℂ), (0:ℂ))) + ((r : ℂ), (0:ℂ))
    ext <;> simp
    ring
  · intro r p
    show HasFDerivAt (fun q : ℂ × ℂ => q + ((r : ℂ), (0:ℂ))) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) p
    exact (hasFDerivAt_id p).add_const _
  · intro v
    show v.1 * v.2 - v.2 * v.1 = 0
    ring
  · intro v h
    have h1 : v.1 * 1 - v.2 * 0 = 0 := h (0, 1)
    have h2 : v.1 * 0 - v.2 * 1 = 0 := h (1, 0)
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  · intro v
    show (1:ℂ) * v.2 - 0 * v.1 = v.2
    ring
  · refine ⟨(Complex.I, 0), rfl, ?_, ?_⟩
    · intro u hu
      show Complex.I * u.2 - 0 * u.1 = 0
      rw [hu]
      ring
    · rintro ⟨r, hr⟩
      have := congrArg (fun q : ℂ × ℂ => q.1.im) hr
      simp at this
  · rintro ⟨A, hd, hA⟩
    let p₀ : OMA.S_mo_199834.U := ⟨(Complex.I, 0), by show 0 < (Complex.I).im; simp⟩
    have hh : AnalyticOnNhd ℂ (fun t : ℂ => ((A t p₀).val).1) Set.univ :=
      fun z _ => (hd p₀).analyticAt z
    have hk : AnalyticOnNhd ℂ (fun t : ℂ => Complex.I + t) Set.univ :=
      fun z _ => ((differentiable_const _).add differentiable_id).analyticAt z
    have hreal : ∀ r : ℝ, ((A r p₀).val).1 = Complex.I + r := by
      intro r
      rw [hA r p₀]
      rfl
    have ht : Tendsto (fun n : ℕ => (((1 / ((n:ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Complex.ofReal_zero] at this
        exact this
      · show (((1 / ((n:ℝ) + 1) : ℝ)) : ℂ) ≠ 0
        rw [Complex.ofReal_ne_zero]
        positivity
    have hfr : ∃ᶠ z in 𝓝[≠] (0:ℂ), ((A z p₀).val).1 = Complex.I + z :=
      ht.frequently (Eventually.of_forall fun n => hreal _).frequently
    have heq := hh.eq_of_frequently_eq hk hfr
    have e := congrFun heq (-(2 * Complex.I))
    have hp := (A (-(2 * Complex.I)) p₀).property
    change 0 < (((A (-(2 * Complex.I)) p₀).val).1).im at hp
    rw [e] at hp
    norm_num at hp
