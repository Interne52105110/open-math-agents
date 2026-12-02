import OMAStatements.S_arxiv_2611_02859
import Mathlib

/-!
The integral equation makes S differentiable at every t > 0 with derivative g (S t).
Under the linear bound, S u * exp (-|M| u) is nonincreasing on the half line and vanishes at 0,
so S is zero. Under the logarithmic bound, if S t > 0 take the last zero t0 of S before t; on a
short interval after t0 the function -log (S u) * exp (|C| u) is nondecreasing, which bounds S
from below by a positive constant on that interval and contradicts the continuity of S at t0.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02859.main := by
  intro g S hg hbound hS hS0 hint
  have hgS : ContinuousOn (fun r => g (S r)) (Set.Ici 0) :=
    hg.comp hS (fun t ht => hS0 t ht)
  have hderiv : ∀ t, 0 < t → HasDerivAt S (g (S t)) t := by
    intro t ht
    have hI : IntervalIntegrable (fun r => g (S r)) MeasureTheory.volume 0 t := by
      refine ContinuousOn.intervalIntegrable (hgS.mono ?_)
      intro x hx
      rw [Set.uIcc_of_le ht.le] at hx
      exact hx.1
    have hcont : ContinuousAt (fun r => g (S r)) t := hgS.continuousAt (Ici_mem_nhds ht)
    have hmeas : StronglyMeasurableAtFilter (fun r => g (S r)) (nhds t) MeasureTheory.volume :=
      (hgS.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
    have h1 := intervalIntegral.integral_hasDerivAt_right hI hmeas hcont
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds ht] with u hu
    exact hint u hu
  have hS00 : S 0 = 0 := by
    rw [hint 0 le_rfl]
    exact intervalIntegral.integral_same
  rcases hbound with ⟨M, hM⟩ | ⟨C, v₀, hv₀, hC⟩
  · intro t ht
    have hanti : AntitoneOn (fun u => S u * Real.exp (-|M| * u)) (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun x => g (S x) * Real.exp (-|M| * x) +
          S x * (Real.exp (-|M| * x) * (-|M| * 1)))
        (convex_Ici 0) ?_ ?_ ?_
      · exact hS.mul (Continuous.continuousOn (by fun_prop))
      · intro x hx
        rw [interior_Ici] at hx
        exact ((hderiv x hx).mul (((hasDerivAt_id' x).const_mul (-|M|)).exp)).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
        have hSx := hS0 x hx0
        have h2 : g (S x) ≤ |M| * S x :=
          (hM (S x) hSx).trans (mul_le_mul_of_nonneg_right (le_abs_self M) hSx)
        have e : g (S x) * Real.exp (-|M| * x) + S x * (Real.exp (-|M| * x) * (-|M| * 1)) =
            (g (S x) - |M| * S x) * Real.exp (-|M| * x) := by ring
        show g (S x) * Real.exp (-|M| * x) + S x * (Real.exp (-|M| * x) * (-|M| * 1)) ≤ 0
        rw [e]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have h' : S t * Real.exp (-|M| * t) ≤ S 0 * Real.exp (-|M| * 0) := h
    rw [hS00, zero_mul] at h'
    have hle : S t ≤ 0 := by
      by_contra hcon
      exact absurd h' (not_le.mpr (mul_pos (not_le.mp hcon) (Real.exp_pos _)))
    exact le_antisymm hle (hS0 t ht)
  · intro t ht
    by_contra hne
    have hZc : IsClosed (Set.Icc 0 t ∩ S ⁻¹' {0}) :=
      (hS.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton
    have hZk : IsCompact (Set.Icc 0 t ∩ S ⁻¹' {0}) :=
      isCompact_Icc.of_isClosed_subset hZc Set.inter_subset_left
    have hZne : (Set.Icc 0 t ∩ S ⁻¹' {0}).Nonempty := ⟨0, ⟨le_rfl, ht⟩, hS00⟩
    obtain ⟨t0, ht0Z, ht0max⟩ :
        ∃ t0 ∈ Set.Icc 0 t ∩ S ⁻¹' {0}, ∀ u ∈ Set.Icc 0 t ∩ S ⁻¹' {0}, u ≤ t0 :=
      ⟨sSup (Set.Icc 0 t ∩ S ⁻¹' {0}), hZk.sSup_mem hZne,
        fun u hu => le_csSup hZk.bddAbove hu⟩
    obtain ⟨⟨h0t0, ht0t⟩, hSt0'⟩ := ht0Z
    have hSt0 : S t0 = 0 := hSt0'
    have ht0lt : t0 < t := by
      by_contra hcon
      have he : t0 = t := le_antisymm ht0t (not_lt.mp hcon)
      rw [he] at hSt0
      exact hne hSt0
    have hposu : ∀ u, t0 < u → u ≤ t → 0 < S u := by
      intro u hu1 hu2
      have hu0 : 0 ≤ u := h0t0.trans hu1.le
      refine lt_of_le_of_ne (hS0 u hu0) (fun h0 => ?_)
      have hle : u ≤ t0 := ht0max u ⟨⟨hu0, hu2⟩, h0.symm⟩
      linarith
    have hv₁ : 0 < min v₀ 1 := lt_min hv₀ one_pos
    obtain ⟨δ, hδ, hδS⟩ := Metric.continuousWithinAt_iff.mp (hS t0 h0t0) (min v₀ 1) hv₁
    have ht2a : t0 < min t (t0 + δ / 2) := lt_min ht0lt (by linarith)
    have ht2b : min t (t0 + δ / 2) ≤ t := min_le_left _ _
    have ht2c : min t (t0 + δ / 2) ≤ t0 + δ / 2 := min_le_right _ _
    generalize min t (t0 + δ / 2) = t2 at ht2a ht2b ht2c
    have hsmall : ∀ u, t0 < u → u ≤ t2 → S u < min v₀ 1 := by
      intro u hu1 hu2
      have hd : dist u t0 < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith
      have h := hδS (show u ∈ Set.Ici (0 : ℝ) from h0t0.trans hu1.le) hd
      rw [hSt0, Real.dist_eq, sub_zero, abs_of_pos (hposu u hu1 (hu2.trans ht2b))] at h
      exact h
    have hmono : MonotoneOn (fun u => -Real.log (S u) * Real.exp (|C| * u))
        (Set.Ioc t0 t2) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun x => -(g (S x) / S x) * Real.exp (|C| * x) +
          -Real.log (S x) * (Real.exp (|C| * x) * (|C| * 1)))
        (convex_Ioc t0 t2) ?_ ?_ ?_
      · have c0 : ContinuousOn S (Set.Ioc t0 t2) :=
          hS.mono (fun u hu => h0t0.trans hu.1.le)
        have c1 : ContinuousOn (fun u => Real.log (S u)) (Set.Ioc t0 t2) :=
          c0.log (fun u hu => (hposu u hu.1 (hu.2.trans ht2b)).ne')
        have c2 : ContinuousOn (fun u => -Real.log (S u)) (Set.Ioc t0 t2) := c1.neg
        exact c2.mul (Continuous.continuousOn (by fun_prop))
      · intro x hx
        rw [interior_Ioc] at hx
        have hx0 : 0 < x := lt_of_le_of_lt h0t0 hx.1
        have hSx : S x ≠ 0 := (hposu x hx.1 (hx.2.le.trans ht2b)).ne'
        have d1 : HasDerivAt (fun u => -Real.log (S u)) (-(g (S x) / S x)) x :=
          ((hderiv x hx0).log hSx).neg
        exact (d1.mul (((hasDerivAt_id' x).const_mul |C|).exp)).hasDerivWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        have hs : 0 < S x := hposu x hx.1 (hx.2.le.trans ht2b)
        have hsm := hsmall x hx.1 hx.2.le
        have hsv : S x ≤ v₀ := hsm.le.trans (min_le_left _ _)
        have hs1 : S x ≤ 1 := hsm.le.trans (min_le_right _ _)
        have hL : Real.log (S x) ≤ 0 := Real.log_nonpos hs.le hs1
        have h1 : g (S x) ≤ C * S x * (-Real.log (S x)) := by
          have h := hC (S x) hs hsv
          rwa [one_div, Real.log_inv] at h
        have h3 : 0 ≤ S x * (-Real.log (S x)) := mul_nonneg hs.le (by linarith)
        have h4 : C * (S x * (-Real.log (S x))) ≤ |C| * (S x * (-Real.log (S x))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) h3
        have hq : g (S x) / S x ≤ |C| * (-Real.log (S x)) := by
          rw [div_le_iff₀ hs]
          linarith
        have e : -(g (S x) / S x) * Real.exp (|C| * x) +
            -Real.log (S x) * (Real.exp (|C| * x) * (|C| * 1)) =
            (|C| * (-Real.log (S x)) - g (S x) / S x) * Real.exp (|C| * x) := by ring
        show 0 ≤ -(g (S x) / S x) * Real.exp (|C| * x) +
            -Real.log (S x) * (Real.exp (|C| * x) * (|C| * 1))
        rw [e]
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have ht2mem : t2 ∈ Set.Ioc t0 t2 := ⟨ht2a, le_rfl⟩
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = -Real.log (S t2) * Real.exp (|C| * t2) := ⟨_, rfl⟩
    have hlow : ∀ u ∈ Set.Ioc t0 t2, Real.exp (-K) ≤ S u := by
      intro u hu
      have hs : 0 < S u := hposu u hu.1 (hu.2.trans ht2b)
      have hs1 : S u ≤ 1 := (hsmall u hu.1 hu.2).le.trans (min_le_right _ _)
      have hL : Real.log (S u) ≤ 0 := Real.log_nonpos hs.le hs1
      have hm : -Real.log (S u) * Real.exp (|C| * u) ≤
          -Real.log (S t2) * Real.exp (|C| * t2) := hmono hu ht2mem hu.2
      rw [← hK] at hm
      have hE : 1 ≤ Real.exp (|C| * u) :=
        Real.one_le_exp (mul_nonneg (abs_nonneg C) (h0t0.trans hu.1.le))
      have h5 : 0 ≤ -Real.log (S u) * (Real.exp (|C| * u) - 1) :=
        mul_nonneg (neg_nonneg.mpr hL) (sub_nonneg.mpr hE)
      rw [← Real.le_log_iff_exp_le hs]
      nlinarith [h5, hm]
    have hA : IsClosed (Set.Icc t0 t2 ∩ S ⁻¹' Set.Ici (Real.exp (-K))) :=
      (hS.mono (fun u hu => h0t0.trans hu.1)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have hsub : Set.Ioc t0 t2 ⊆ Set.Icc t0 t2 ∩ S ⁻¹' Set.Ici (Real.exp (-K)) :=
      fun u hu => ⟨⟨hu.1.le, hu.2⟩, hlow u hu⟩
    have hcl := closure_minimal hsub hA
    rw [closure_Ioc ht2a.ne] at hcl
    have hfin : Real.exp (-K) ≤ S t0 := (hcl ⟨le_rfl, ht2a.le⟩).2
    rw [hSt0] at hfin
    exact absurd hfin (not_le.mpr (Real.exp_pos _))
