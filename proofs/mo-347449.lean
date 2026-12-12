import OMAStatements.S_mo_347449
import Mathlib

/-!
Forward times first (statement `key`, for any field `w` differentiable at its zero `p`, `A = Dw(p)`).
Fix `c` small and `δ` with `‖w z - A (z - p)‖ ≤ c ‖z - p‖` on the ball of radius `δ`, so
`‖w z‖ ≤ L ‖z - p‖` there (`L = ‖A‖ + 1`).  A first-exit-time argument with Gronwall's inequality
shows that a trajectory starting at `y` with `‖y - p‖ e^{L T} < δ` stays in the ball on `[0, T]` and
satisfies `‖ψ_s y - p‖ ≤ ‖y - p‖ e^{L s}` (in particular `ψ_T p = p`).  Then
`z(s) = exp(-s A) (ψ_s x - p)` has derivative `exp(-s A) (w(ψ_s x) - A (ψ_s x - p))`, of norm at most
`C0 c ‖x - p‖ e^{L T}`, and the mean value inequality gives
`‖ψ_T x - p - exp(T A)(x - p)‖ ≤ K c ‖x - p‖ ≤ ε ‖x - p‖`.
Backward times: apply `key` to the field `-v` and the flow `s ↦ φ (-s)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_347449.main := by
  intro E _ _ _ v hv p hvp φ hφ0 hφ t
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have key : ∀ (w : E → E) (ψ : ℝ → E → E), DifferentiableAt ℝ w p → w p = 0 →
      (∀ x, ψ 0 x = x) → (∀ x t, HasDerivAt (fun s => ψ s x) (w (ψ t x)) t) →
      ∀ T : ℝ, 0 ≤ T → HasFDerivAt (ψ T) (NormedSpace.exp (T • fderiv ℝ w p)) p := by
    intro w ψ hw hwp hψ0 hψ T hT
    have hwA : HasFDerivAt w (fderiv ℝ w p) p := hw.hasFDerivAt
    generalize fderiv ℝ w p = A at hwA ⊢
    obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T)
      (f := fun s : ℝ => NormedSpace.exp (s • (-A)))
      (fun s _ => (hasDerivAt_exp_smul_const (-A) s).continuousAt.continuousWithinAt)
    have hC0nn : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0 ⟨le_rfl, hT⟩)
    have hinv : NormedSpace.exp (T • A) * NormedSpace.exp (T • (-A)) = 1 := by
      have hball : ∀ B : E →L[ℝ] E,
          B ∈ Metric.eball (0 : E →L[ℝ] E) (NormedSpace.expSeries ℝ (E →L[ℝ] E)).radius :=
        fun B => (NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _
      rw [smul_neg, ← NormedSpace.exp_add_of_commute_of_mem_ball
        (Commute.refl (T • A)).neg_right (hball _) (hball _), add_neg_cancel,
        NormedSpace.exp_zero]
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ‖A‖ + 1 := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by
      rw [hL]
      linarith [norm_nonneg A]
    obtain ⟨K, hK⟩ : ∃ K : ℝ,
        K = ‖NormedSpace.exp (T • A)‖ * (C0 * Real.exp (L * T) * T) := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by
      rw [hK]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hC0nn (Real.exp_pos _).le) hT)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (ε / (K + 1)) := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hc]
      exact lt_min one_pos (div_pos hε (by linarith))
    have hc1 : c ≤ 1 := by
      rw [hc]
      exact min_le_left _ _
    have hKc : K * c ≤ ε := by
      have h9 : c ≤ ε / (K + 1) := by
        rw [hc]
        exact min_le_right _ _
      have h10 : c * (K + 1) ≤ ε := (le_div_iff₀ (by linarith)).1 h9
      nlinarith [hc0.le, hK0, h10]
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 (Asymptotics.isLittleO_iff.1 hwA.isLittleO hc0)
    have hδb' : ∀ y : E, ‖y - p‖ < δ → ‖w y - A (y - p)‖ ≤ c * ‖y - p‖ := by
      intro y hy
      have h := hδb (show dist y p < δ by
        rw [dist_eq_norm]
        exact hy)
      simp only [hwp, sub_zero] at h
      exact h
    have hwb : ∀ z : E, ‖z - p‖ < δ → ‖w z‖ ≤ L * ‖z - p‖ := by
      intro z hz
      have h1 := hδb' z hz
      have h2 : ‖A (z - p)‖ ≤ ‖A‖ * ‖z - p‖ := A.le_opNorm _
      have h3 : ‖w z‖ ≤ ‖w z - A (z - p)‖ + ‖A (z - p)‖ := by
        have h := norm_add_le (w z - A (z - p)) (A (z - p))
        rwa [sub_add_cancel] at h
      have h4 : c * ‖z - p‖ ≤ 1 * ‖z - p‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
      rw [hL]
      linarith
    have conf : ∀ y : E, ‖y - p‖ * Real.exp (L * T) < δ → ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖ψ s y - p‖ ≤ ‖y - p‖ * Real.exp (L * s) := by
      intro y hy
      have hder : ∀ s : ℝ, HasDerivAt (fun s => ψ s y - p) (w (ψ s y)) s :=
        fun s => (hψ y s).sub_const p
      have hcont : Continuous (fun s => ψ s y - p) :=
        continuous_iff_continuousAt.2 (fun s => (hder s).continuousAt)
      have step : ∀ b : ℝ, (∀ s ∈ Set.Ico (0 : ℝ) b, ‖ψ s y - p‖ < δ) →
          ∀ s ∈ Set.Icc (0 : ℝ) b, ‖ψ s y - p‖ ≤ ‖y - p‖ * Real.exp (L * s) := by
        intro b hin s hs
        have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => ψ s y - p)
          (f' := fun s => w (ψ s y)) (δ := ‖y - p‖) (K := L) (ε := 0) (a := 0) (b := b)
          hcont.continuousOn (fun r _ => (hder r).hasDerivWithinAt)
          (le_of_eq (by
            show ‖ψ 0 y - p‖ = ‖y - p‖
            rw [hψ0]))
          (fun r hr => le_of_le_of_eq (hwb _ (hin r hr)) (add_zero _).symm) s hs
        rw [gronwallBound_ε0, sub_zero] at hg
        exact hg
      have hall : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖ψ s y - p‖ < δ := by
        intro s0 hs0
        by_contra hbad
        have hclosed : IsClosed (Set.Icc (0 : ℝ) T ∩ {s | δ ≤ ‖ψ s y - p‖}) :=
          isClosed_Icc.inter (isClosed_le continuous_const hcont.norm)
        have hne : (Set.Icc (0 : ℝ) T ∩ {s | δ ≤ ‖ψ s y - p‖}).Nonempty :=
          ⟨s0, hs0, not_lt.1 hbad⟩
        have hbdd : BddBelow (Set.Icc (0 : ℝ) T ∩ {s | δ ≤ ‖ψ s y - p‖}) :=
          ⟨0, fun r hr => hr.1.1⟩
        have hmem := hclosed.csInf_mem hne hbdd
        have hle : ∀ r ∈ Set.Icc (0 : ℝ) T ∩ {s | δ ≤ ‖ψ s y - p‖},
            sInf (Set.Icc (0 : ℝ) T ∩ {s | δ ≤ ‖ψ s y - p‖}) ≤ r := fun r hr => csInf_le hbdd hr
        generalize sInf (Set.Icc (0 : ℝ) T ∩ {s | δ ≤ ‖ψ s y - p‖}) = s1 at hmem hle
        have hlt : ∀ r ∈ Set.Ico (0 : ℝ) s1, ‖ψ r y - p‖ < δ := by
          intro r hr
          by_contra hr2
          exact absurd hr.2 (not_lt.2 (hle r ⟨⟨hr.1, hr.2.le.trans hmem.1.2⟩, not_lt.1 hr2⟩))
        have h5 := step s1 hlt s1 ⟨hmem.1.1, le_rfl⟩
        have h6 : ‖y - p‖ * Real.exp (L * s1) ≤ ‖y - p‖ * Real.exp (L * T) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hmem.1.2 hL0)) (norm_nonneg _)
        have h7 : δ ≤ ‖ψ s1 y - p‖ := hmem.2
        linarith
      exact fun s hs => step T (fun r hr => hall r ⟨hr.1, hr.2.le⟩) s hs
    have hpp : ψ T p = p := by
      have h := conf p (by
        rw [sub_self, norm_zero, zero_mul]
        exact hδ) T ⟨hT, le_rfl⟩
      rw [sub_self, norm_zero, zero_mul] at h
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
    filter_upwards [Metric.ball_mem_nhds p (show 0 < δ * Real.exp (-(L * T)) by positivity)]
      with x hx
    show ‖ψ T x - ψ T p - (NormedSpace.exp (T • A)) (x - p)‖ ≤ ε * ‖x - p‖
    have hxδ : ‖x - p‖ * Real.exp (L * T) < δ := by
      have h : ‖x - p‖ < δ * Real.exp (-(L * T)) := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.1 hx
      calc ‖x - p‖ * Real.exp (L * T) < δ * Real.exp (-(L * T)) * Real.exp (L * T) :=
            mul_lt_mul_of_pos_right h (Real.exp_pos _)
        _ = δ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hcx := conf x hxδ
    have hcxT : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖ψ s x - p‖ ≤ ‖x - p‖ * Real.exp (L * T) :=
      fun s hs => (hcx s hs).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL0)) (norm_nonneg _))
    have hz : ∀ s : ℝ, HasDerivAt (fun s => (NormedSpace.exp (s • (-A))) (ψ s x - p))
        ((NormedSpace.exp (s • (-A)) * (-A)) (ψ s x - p)
          + (NormedSpace.exp (s • (-A))) (w (ψ s x))) s :=
      fun s => (hasDerivAt_exp_smul_const (-A) s).clm_apply ((hψ x s).sub_const p)
    have hzb : ∀ s ∈ Set.Ico (0 : ℝ) T,
        ‖(NormedSpace.exp (s • (-A)) * (-A)) (ψ s x - p)
          + (NormedSpace.exp (s • (-A))) (w (ψ s x))‖
          ≤ C0 * (c * (‖x - p‖ * Real.exp (L * T))) := by
      intro s hs
      have hsI : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
      have e : (NormedSpace.exp (s • (-A)) * (-A)) (ψ s x - p)
          + (NormedSpace.exp (s • (-A))) (w (ψ s x))
          = (NormedSpace.exp (s • (-A))) (w (ψ s x) - A (ψ s x - p)) := by
        show (NormedSpace.exp (s • (-A))) (-(A (ψ s x - p)))
          + (NormedSpace.exp (s • (-A))) (w (ψ s x))
          = (NormedSpace.exp (s • (-A))) (w (ψ s x) - A (ψ s x - p))
        rw [(NormedSpace.exp (s • (-A))).map_neg (A (ψ s x - p)),
          (NormedSpace.exp (s • (-A))).map_sub (w (ψ s x)) (A (ψ s x - p))]
        abel
      rw [e]
      have h1 : ‖w (ψ s x) - A (ψ s x - p)‖ ≤ c * ‖ψ s x - p‖ :=
        hδb' _ (lt_of_le_of_lt (hcxT s hsI) hxδ)
      calc ‖(NormedSpace.exp (s • (-A))) (w (ψ s x) - A (ψ s x - p))‖
          ≤ ‖NormedSpace.exp (s • (-A))‖ * ‖w (ψ s x) - A (ψ s x - p)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C0 * (c * (‖x - p‖ * Real.exp (L * T))) :=
            mul_le_mul (hC0 s hsI)
              (h1.trans (mul_le_mul_of_nonneg_left (hcxT s hsI) hc0.le)) (norm_nonneg _) hC0nn
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s => (NormedSpace.exp (s • (-A))) (ψ s x - p)) (a := 0) (b := T)
      (C := C0 * (c * (‖x - p‖ * Real.exp (L * T))))
      (fun s _ => (hz s).hasDerivWithinAt) hzb T ⟨hT, le_rfl⟩
    have hmv' : ‖(NormedSpace.exp (T • (-A))) (ψ T x - p)
        - (NormedSpace.exp ((0 : ℝ) • (-A))) (ψ 0 x - p)‖
        ≤ C0 * (c * (‖x - p‖ * Real.exp (L * T))) * (T - 0) := hmv
    have h8 : (NormedSpace.exp (T • A)) ((NormedSpace.exp (T • (-A))) (ψ T x - p))
        = ψ T x - p :=
      congrArg (fun B : E →L[ℝ] E => B (ψ T x - p)) hinv
    have hfin : ψ T x - ψ T p - (NormedSpace.exp (T • A)) (x - p)
        = (NormedSpace.exp (T • A)) ((NormedSpace.exp (T • (-A))) (ψ T x - p)
          - (NormedSpace.exp ((0 : ℝ) • (-A))) (ψ 0 x - p)) := by
      rw [hpp, hψ0, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
        (NormedSpace.exp (T • A)).map_sub ((NormedSpace.exp (T • (-A))) (ψ T x - p)) (x - p),
        h8]
    rw [hfin]
    have hrew : ‖NormedSpace.exp (T • A)‖
        * (C0 * (c * (‖x - p‖ * Real.exp (L * T))) * (T - 0)) = K * c * ‖x - p‖ := by
      rw [hK]
      ring
    calc ‖(NormedSpace.exp (T • A)) ((NormedSpace.exp (T • (-A))) (ψ T x - p)
          - (NormedSpace.exp ((0 : ℝ) • (-A))) (ψ 0 x - p))‖
        ≤ ‖NormedSpace.exp (T • A)‖ * ‖(NormedSpace.exp (T • (-A))) (ψ T x - p)
          - (NormedSpace.exp ((0 : ℝ) • (-A))) (ψ 0 x - p)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖NormedSpace.exp (T • A)‖
          * (C0 * (c * (‖x - p‖ * Real.exp (L * T))) * (T - 0)) :=
          mul_le_mul_of_nonneg_left hmv' (norm_nonneg _)
      _ = K * c * ‖x - p‖ := hrew
      _ ≤ ε * ‖x - p‖ := mul_le_mul_of_nonneg_right hKc (norm_nonneg _)
  have hvd : DifferentiableAt ℝ v p := (hv.differentiable one_ne_zero).differentiableAt
  rcases le_total 0 t with ht | ht
  · exact key v φ hvd hvp hφ0 hφ t ht
  · have hneg : HasFDerivAt (fun x => -v x) (-fderiv ℝ v p) p := hvd.hasFDerivAt.neg
    have e : fderiv ℝ (fun x => -v x) p = -fderiv ℝ v p := hneg.fderiv
    have h := key (fun x => -v x) (fun s x => φ (-s) x) hneg.differentiableAt
      (show -v p = 0 by rw [hvp, neg_zero])
      (fun x => show φ (-0) x = x by
        rw [neg_zero]
        exact hφ0 x)
      (fun x τ => by
        have hd := HasDerivAt.scomp τ (hφ x (-τ)) (hasDerivAt_neg' τ)
        rw [neg_one_smul] at hd
        exact hd)
      (-t) (by linarith)
    rw [e, smul_neg, neg_smul] at h
    simp only [neg_neg] at h
    exact h
