import OMAStatements.S_mo_308305
import Mathlib

/-!
A function in `H^{k+1}` agrees on `[0,1]` with the absolutely continuous primitive `F` of its weak
derivative, and `F' = f'` almost everywhere (Lebesgue differentiation).  The fundamental theorem
of calculus for absolutely continuous functions then gives the product rule
`f h = f(0) h(0) + ∫ (f' h + f h')` and, since `1/G` is absolutely continuous when `G` is
absolutely continuous and bounded below by a positive constant, the reciprocal rule
`1/g = 1/g(0) + ∫ -(1/g)(1/g) g'`.  By induction on `k`: `H^{k+1} ⊆ H^k`, `H^k` is stable under
sums and negation, `H^{k+1} · H^k ⊆ H^k`, `H^{k+1}` is an algebra, and finally `1/g ∈ H^{k+1}`.
-/

open MeasureTheory Set in
open OMA.S_mo_308305 in
theorem OMA.solution : type_of% @OMA.S_mo_308305.main := by
  have hS : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev (k + 1) f ↔ ∃ f' : ℝ → ℝ, IsSobolev k f' ∧
      ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t := fun k f => Iff.rfl
  have hS0 : ∀ f : ℝ → ℝ, IsSobolev 0 f ↔ MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun f => Iff.rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsub : ∀ x ∈ Icc (0 : ℝ) 1, uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
    intro x hx
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hx.2
  have hII : ∀ u : ℝ → ℝ, MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      IntervalIntegrable u volume 0 1 := by
    intro u hu
    have h1 : Integrable u (volume.restrict (Icc (0 : ℝ) 1)) := hu.integrable one_le_two
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr h1
  have hCL : ∀ c : ℝ → ℝ, ContinuousOn c (Icc (0 : ℝ) 1) →
      ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |c x| ≤ C := by
    intro c hc
    obtain ⟨x0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.abs
    exact ⟨|c x0|, fun y hy => isMaxOn_iff.mp hmax y hy⟩
  have hCM : ∀ c : ℝ → ℝ, ContinuousOn c (Icc (0 : ℝ) 1) →
      MemLp c 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro c hc
    obtain ⟨C, hC⟩ := hCL c hc
    exact MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))
  have hB : ∀ c u : ℝ → ℝ, ContinuousOn c (Icc (0 : ℝ) 1) →
      MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      MemLp (fun x => c x * u x) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro c u hc hu
    obtain ⟨C, hC⟩ := hCL c hc
    refine hu.of_le_mul (c := C)
      ((hc.aestronglyMeasurable measurableSet_Icc).mul hu.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    show ‖c x * u x‖ ≤ C * ‖u x‖
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  have hprim : ∀ f f' : ℝ → ℝ, IntervalIntegrable f' volume 0 1 →
      (∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t) →
      ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, F x = f x) ∧
        (∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → HasDerivAt F (f' x) x) := by
    intro f f' hi hff
    refine ⟨fun x => f 0 + ∫ t in (0 : ℝ)..x, f' t, ?_, fun x hx => (hff x hx).symm, ?_⟩
    · have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 1 :=
        contDiffOn_const.absolutelyContinuousOnInterval
      exact h1.add (hi.absolutelyContinuousOnInterval_intervalIntegral (by simp))
    · filter_upwards [hi.ae_hasDerivAt_integral] with x hx hxI
      have h := hx (by rwa [uIcc_of_le zero_le_one]) 0 (by simp)
      exact h.const_add (f 0)
  have hcont : ∀ f f' : ℝ → ℝ, IntervalIntegrable f' volume 0 1 →
      (∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t) →
      ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro f f' hi hff
    obtain ⟨F, hF, hFf, _⟩ := hprim f f' hi hff
    have h := hF.continuousOn
    rw [uIcc_of_le zero_le_one] at h
    exact h.congr (fun x hx => (hFf x hx).symm)
  have hm0 : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev k f →
      MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro k
    induction k with
    | zero =>
      intro f h
      exact (hS0 f).mp h
    | succ k ih =>
      intro f h
      obtain ⟨f', hf', hff⟩ := (hS k f).mp h
      exact hCM f (hcont f f' (hII f' (ih f' hf')) hff)
  have hm : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev k f := by
    intro k
    induction k with
    | zero =>
      intro f h
      exact (hS0 f).mpr (hm0 1 f h)
    | succ k ih =>
      intro f h
      obtain ⟨f', hf', hff⟩ := (hS (k + 1) f).mp h
      exact (hS k f).mpr ⟨f', ih f' hf', hff⟩
  have hadd : ∀ (k : ℕ) (f h : ℝ → ℝ), IsSobolev k f → IsSobolev k h →
      IsSobolev k (fun x => f x + h x) := by
    intro k
    induction k with
    | zero =>
      intro f h hf hh
      exact (hS0 _).mpr (MemLp.add ((hS0 f).mp hf) ((hS0 h).mp hh))
    | succ k ih =>
      intro f h hf hh
      obtain ⟨f', hf', hff⟩ := (hS k f).mp hf
      obtain ⟨h', hh', hhh⟩ := (hS k h).mp hh
      refine (hS k _).mpr ⟨fun x => f' x + h' x, ih f' h' hf' hh', fun x hx => ?_⟩
      have i1 : IntervalIntegrable f' volume 0 x := (hII f' (hm0 k f' hf')).mono_set (hsub x hx)
      have i2 : IntervalIntegrable h' volume 0 x := (hII h' (hm0 k h' hh')).mono_set (hsub x hx)
      show f x + h x = f 0 + h 0 + ∫ t in (0 : ℝ)..x, (f' t + h' t)
      rw [intervalIntegral.integral_add i1 i2, hff x hx, hhh x hx]
      ring
  have hneg : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev k f → IsSobolev k (fun x => -f x) := by
    intro k
    induction k with
    | zero =>
      intro f hf
      exact (hS0 _).mpr (MemLp.neg ((hS0 f).mp hf))
    | succ k ih =>
      intro f hf
      obtain ⟨f', hf', hff⟩ := (hS k f).mp hf
      refine (hS k _).mpr ⟨fun x => -f' x, ih f' hf', fun x hx => ?_⟩
      show -f x = -f 0 + ∫ t in (0 : ℝ)..x, -f' t
      rw [intervalIntegral.integral_neg, hff x hx]
      ring
  have hprod : ∀ f f' h h' : ℝ → ℝ, IntervalIntegrable f' volume 0 1 →
      IntervalIntegrable h' volume 0 1 →
      (∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t) →
      (∀ x ∈ Icc (0 : ℝ) 1, h x = h 0 + ∫ t in (0 : ℝ)..x, h' t) →
      ∀ x ∈ Icc (0 : ℝ) 1,
        f x * h x = f 0 * h 0 + ∫ t in (0 : ℝ)..x, (f' t * h t + f t * h' t) := by
    intro f f' h h' hif hih hff hhh x hx
    obtain ⟨F, hF, hFf, hFd⟩ := hprim f f' hif hff
    obtain ⟨H, hH, hHh, hHd⟩ := hprim h h' hih hhh
    have hFx := hF.mono (hsub x hx)
    have hHx := hH.mono (hsub x hx)
    have e1 : ∫ t in (0 : ℝ)..x, deriv (fun t => F t * H t) t = F x * H x - F 0 * H 0 :=
      (hFx.fun_mul hHx).integral_deriv_eq_sub
    have e2 : ∫ t in (0 : ℝ)..x, (f' t * h t + f t * h' t) =
        ∫ t in (0 : ℝ)..x, deriv (fun t => F t * H t) t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hFd, hHd] with t h1 h2 ht
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le hx.1] at ht
        exact ⟨ht.1.le, ht.2.trans hx.2⟩
      have hd := ((h1 htI).mul (h2 htI)).deriv
      rw [hFf t htI, hHh t htI] at hd
      exact hd.symm
    rw [e2, e1, hFf x hx, hHh x hx, hFf 0 h0, hHh 0 h0]
    ring
  have hmul : ∀ (k : ℕ) (f u : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev k u →
      IsSobolev k (fun x => f x * u x) := by
    intro k
    induction k with
    | zero =>
      intro f u hf hu
      obtain ⟨f', hf', hff⟩ := (hS 0 f).mp hf
      exact (hS0 _).mpr (hB f u (hcont f f' (hII f' ((hS0 f').mp hf')) hff) ((hS0 u).mp hu))
    | succ k ih =>
      intro f u hf hu
      have hfk : IsSobolev (k + 1) f := hm (k + 1) f hf
      have huk : IsSobolev k u := hm k u hu
      obtain ⟨f', hf', hff⟩ := (hS (k + 1) f).mp hf
      obtain ⟨u', hu', huu⟩ := (hS k u).mp hu
      refine (hS k _).mpr ⟨fun x => f' x * u x + f x * u' x,
        hadd k _ _ (ih f' u hf' huk) (ih f u' hfk hu'), ?_⟩
      exact hprod f f' u u' (hII f' (hm0 _ f' hf')) (hII u' (hm0 _ u' hu')) hff huu
  have hmul' : ∀ (k : ℕ) (f u : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev k u →
      IsSobolev k (fun x => u x * f x) := by
    intro k f u hf hu
    have h := hmul k f u hf hu
    have e : (fun x => u x * f x) = fun x => f x * u x := funext fun x => mul_comm _ _
    rw [e]
    exact h
  have hmul2 : ∀ (k : ℕ) (f h : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev (k + 1) h →
      IsSobolev (k + 1) (fun x => f x * h x) := by
    intro k f h hf hh
    obtain ⟨f', hf', hff⟩ := (hS k f).mp hf
    obtain ⟨h', hh', hhh⟩ := (hS k h).mp hh
    refine (hS k _).mpr ⟨fun x => f' x * h x + f x * h' x,
      hadd k _ _ (hmul' k h f' hh hf') (hmul k f h' hf hh'), ?_⟩
    exact hprod f f' h h' (hII f' (hm0 _ f' hf')) (hII h' (hm0 _ h' hh')) hff hhh
  have hinv : ∀ g g' : ℝ → ℝ, IntervalIntegrable g' volume 0 1 →
      (∀ x ∈ Icc (0 : ℝ) 1, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) →
      ContinuousOn (fun x => (g x)⁻¹) (Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        (g x)⁻¹ = (g 0)⁻¹ + ∫ t in (0 : ℝ)..x, -((g t)⁻¹ * ((g t)⁻¹ * g' t)) := by
    intro g g' hi hgg hpos
    obtain ⟨G, hG, hGg, hGd⟩ := hprim g g' hi hgg
    have hgc : ContinuousOn g (Icc (0 : ℝ) 1) := hcont g g' hi hgg
    obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hgc
    have hmpos : 0 < g x0 := hpos x0 hx0
    have hge : ∀ y ∈ Icc (0 : ℝ) 1, g x0 ≤ G y := by
      intro y hy
      rw [hGg y hy]
      exact isMinOn_iff.mp hmin y hy
    have hR : AbsolutelyContinuousOnInterval (fun x => (G x)⁻¹) 0 1 := by
      rw [absolutelyContinuousOnInterval_iff] at hG ⊢
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := hG (ε * (g x0) ^ 2) (by positivity)
      refine ⟨δ, hδ, fun E hE hsum => ?_⟩
      have h1 := h E hE hsum
      have h2 : ∑ i ∈ Finset.range E.1, dist ((G (E.2 i).1)⁻¹) ((G (E.2 i).2)⁻¹) ≤
          ∑ i ∈ Finset.range E.1, dist (G (E.2 i).1) (G (E.2 i).2) / (g x0) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have ha := hE.1 i hi
        rw [uIcc_of_le zero_le_one] at ha
        have hp := hge _ ha.1
        have hq := hge _ ha.2
        have hp0 : 0 < G (E.2 i).1 := lt_of_lt_of_le hmpos hp
        have hq0 : 0 < G (E.2 i).2 := lt_of_lt_of_le hmpos hq
        have key : |(G (E.2 i).1)⁻¹ - (G (E.2 i).2)⁻¹| ≤
            |G (E.2 i).1 - G (E.2 i).2| / (g x0) ^ 2 := by
          rw [inv_sub_inv hp0.ne' hq0.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hp0 hq0)]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (by nlinarith [mul_le_mul hp hq hmpos.le hp0.le])
        rw [Real.dist_eq, Real.dist_eq]
        exact key
      rw [← Finset.sum_div] at h2
      exact lt_of_le_of_lt h2 ((div_lt_iff₀ (by positivity)).mpr h1)
    refine ⟨hgc.inv₀ (fun x hx => (hpos x hx).ne'), fun x hx => ?_⟩
    have hRx := hR.mono (hsub x hx)
    have e1 : ∫ t in (0 : ℝ)..x, deriv (fun y => (G y)⁻¹) t = (G x)⁻¹ - (G 0)⁻¹ :=
      hRx.integral_deriv_eq_sub
    have e2 : ∫ t in (0 : ℝ)..x, -((g t)⁻¹ * ((g t)⁻¹ * g' t)) =
        ∫ t in (0 : ℝ)..x, deriv (fun y => (G y)⁻¹) t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hGd] with t h1 ht
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le hx.1] at ht
        exact ⟨ht.1.le, ht.2.trans hx.2⟩
      have hG0 : G t ≠ 0 := by
        rw [hGg t htI]
        exact (hpos t htI).ne'
      have hd : HasDerivAt (fun y => (G y)⁻¹) (-g' t / G t ^ 2) t := (h1 htI).inv hG0
      rw [hd.deriv, hGg t htI]
      ring
    rw [e2, e1, hGg x hx, hGg 0 h0]
    ring
  have hrec : ∀ (k : ℕ) (g : ℝ → ℝ), IsSobolev (k + 1) g → (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) →
      IsSobolev (k + 1) (fun x => (g x)⁻¹) := by
    intro k
    induction k with
    | zero =>
      intro g hg hpos
      obtain ⟨g', hg', hgg⟩ := (hS 0 g).mp hg
      have hg2 := (hS0 g').mp hg'
      obtain ⟨hc, hid⟩ := hinv g g' (hII g' hg2) hgg hpos
      refine (hS 0 _).mpr ⟨fun t => -((g t)⁻¹ * ((g t)⁻¹ * g' t)), ?_, hid⟩
      exact hneg 0 _ ((hS0 _).mpr (hB _ _ hc (hB _ _ hc hg2)))
    | succ k ih =>
      intro g hg hpos
      have hr : IsSobolev (k + 1) (fun x => (g x)⁻¹) := ih g (hm (k + 1) g hg) hpos
      obtain ⟨g', hg', hgg⟩ := (hS (k + 1) g).mp hg
      obtain ⟨_, hid⟩ := hinv g g' (hII g' (hm0 _ g' hg')) hgg hpos
      refine (hS (k + 1) _).mpr ⟨fun t => -((g t)⁻¹ * ((g t)⁻¹ * g' t)), ?_, hid⟩
      exact hneg (k + 1) _ (hmul2 k _ _ hr (hmul2 k _ _ hr hg'))
  intro k g hg hpos
  exact hrec k g hg hpos
