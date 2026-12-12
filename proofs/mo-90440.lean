import OMAStatements.S_mo_90440
import Mathlib

/-!
1. `t ↦ |t|^p` has derivative `p |t|^(p-2) t`, and `t ↦ |t|^(p-2) t` has derivative
   `(p-1) |t|^(p-2)` (away from `0` write it as `|t|^p / t`; at `0` use the slope), which is
   continuous; the gradient formula is the sum of the coordinate derivatives.
2. Direct differentiation of `cos (‖v‖ t) b + (sin (‖v‖ t) / ‖v‖) v`.
3. With `c₀ = ⟪a, b⟫`, `w = a - c₀ b`, `θ = arccos c₀` we have `sin θ = ‖w‖`; take
   `v = -(θ / ‖w‖) w` (or `v = 0` when `w = 0`, which forces `a = b`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_90440.main := by
  refine ⟨fun p hp => ?_, fun n b v hb hbv => ?_, fun n a b ha hb hab => ?_⟩
  -- Part 1
  · have hp1 : 1 < p := by linarith
    have hab : ∀ a : ℝ, |a| ^ (p - 2) * a * a = |a| ^ p := by
      intro a
      have h1 : |a| ^ (p - 2 + 2) = |a| ^ (p - 2) * |a| ^ (2 : ℝ) :=
        Real.rpow_add' (abs_nonneg a) (by intro h; linarith)
      rw [sub_add_cancel, Real.rpow_two, sq_abs] at h1
      rw [h1]
      ring
    have hg' : ∀ t : ℝ, HasDerivAt (fun s => |s| ^ (p - 2) * s) ((p - 1) * |t| ^ (p - 2)) t := by
      intro t
      by_cases ht : t = 0
      · subst ht
        rw [hasDerivAt_iff_tendsto_slope]
        have hc : ContinuousAt (fun s : ℝ => |s| ^ (p - 2)) 0 :=
          continuous_abs.continuousAt.rpow_const (Or.inr (by linarith))
        have h0 : (p - 1) * |(0 : ℝ)| ^ (p - 2) = |(0 : ℝ)| ^ (p - 2) := by
          rcases eq_or_lt_of_le hp with h | h
          · rw [← h]
            norm_num
          · rw [abs_zero, Real.zero_rpow (sub_pos.2 h).ne']
            ring
        rw [h0]
        refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ 0 := hs
        simp only [slope_def_field, mul_zero, sub_zero]
        rw [mul_div_assoc, div_self hs', mul_one]
      · have hd := (hasDerivAt_abs_rpow t hp1).fun_div (hasDerivAt_id' t) ht
        refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
        · rw [← hab t, div_eq_iff (pow_ne_zero 2 ht)]
          ring
        · filter_upwards [eventually_ne_nhds ht] with s hs
          rw [← hab s, eq_div_iff hs]
    have hgd : ∀ t : ℝ, HasDerivAt (fun s => p * |s| ^ (p - 2) * s)
        (p * ((p - 1) * |t| ^ (p - 2))) t := fun t =>
      ((hg' t).const_mul p).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => mul_assoc p _ s)
    have hderiv : deriv (fun t : ℝ => |t| ^ p) = fun t => p * |t| ^ (p - 2) * t :=
      funext fun t => (hasDerivAt_abs_rpow t hp1).deriv
    refine ⟨?_, fun n x hx => ⟨?_, ?_⟩⟩
    · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hasDerivAt_abs_rpow t hp1).differentiableAt, fun h => by simp at h, ?_⟩
      rw [hderiv, contDiff_one_iff_deriv]
      refine ⟨fun t => (hgd t).differentiableAt, ?_⟩
      have e : deriv (fun s : ℝ => p * |s| ^ (p - 2) * s) = fun t => p * ((p - 1) * |t| ^ (p - 2)) :=
        funext fun t => (hgd t).deriv
      rw [e]
      exact continuous_const.mul (continuous_const.mul
        (continuous_abs.rpow_const fun _ => Or.inr (by linarith)))
    · refine HasFDerivAt.fun_sum fun i _ => ?_
      have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
      exact (hasDerivAt_abs_rpow (x i) hp1).comp_hasFDerivAt x hL
    · have e : ∀ i : Fin n, p * |x i| ^ (p - 2) * x i * x i = p * |x i| ^ p := by
        intro i
        rw [← hab (x i)]
        ring
      simp only [e]
      rw [← Finset.mul_sum, hx, mul_one]
  -- Part 2
  · intro expMap
    have hbv' : inner ℝ v b = 0 := by rw [real_inner_comm]; exact hbv
    by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.1 hv
      have hE : expMap v = fun _ => b := funext fun t => if_pos hv
      refine ⟨fun t => ?_, congrFun hE 0, ?_, fun t => ?_⟩
      · rw [hE]
        exact hb
      · rw [hE, hv0]
        exact hasDerivAt_const 0 b
      · rw [hE]
        have e : (fun s : ℝ => deriv (fun _ : ℝ => b) s) = fun _ => 0 :=
          funext fun s => deriv_const s b
        rw [e, hv]
        refine (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))).congr_deriv ?_
        simp
    · have hE : expMap v = fun t => Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v :=
        funext fun t => if_neg hv
      have hu : ‖v‖ * ‖v‖⁻¹ = 1 := mul_inv_cancel₀ hv
      have h1 : ∀ t : ℝ, HasDerivAt (fun t => ‖v‖ * t) (‖v‖ * 1) t :=
        fun t => (hasDerivAt_id' t).const_mul ‖v‖
      have hd1 : ∀ t : ℝ, HasDerivAt
          (fun t => Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v)
          (-(‖v‖ * Real.sin (‖v‖ * t)) • b + Real.cos (‖v‖ * t) • v) t := by
        intro t
        have hc := ((Real.hasDerivAt_cos (‖v‖ * t)).comp t (h1 t)).smul_const b
        have hs := (((Real.hasDerivAt_sin (‖v‖ * t)).comp t (h1 t)).div_const ‖v‖).smul_const v
        refine (hc.fun_add hs).congr_deriv ?_
        have s1 : -Real.sin (‖v‖ * t) * (‖v‖ * 1) = -(‖v‖ * Real.sin (‖v‖ * t)) := by ring
        have s2 : Real.cos (‖v‖ * t) * (‖v‖ * 1) / ‖v‖ = Real.cos (‖v‖ * t) := by
          rw [mul_one, mul_div_assoc, div_self hv, mul_one]
        rw [s1, s2]
      refine ⟨fun t => ?_, by rw [hE]; simp, by rw [hE]; exact (hd1 0).congr_deriv (by simp),
        fun t => ?_⟩
      · rw [hE]
        show ‖Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v‖ = 1
        have hsq : ‖Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v‖ ^ 2 = 1 := by
          have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
          have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
            hbb, hvv, hbv, hbv']
          linear_combination Real.sin_sq_add_cos_sq (‖v‖ * t) +
            Real.sin (‖v‖ * t) ^ 2 * (‖v‖ * ‖v‖⁻¹ + 1) * hu
        refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 ?_
        rw [one_pow]
        exact hsq
      · have hdE : (fun s => deriv (fun t => Real.cos (‖v‖ * t) • b +
            (Real.sin (‖v‖ * t) / ‖v‖) • v) s) =
            fun s => -(‖v‖ * Real.sin (‖v‖ * s)) • b + Real.cos (‖v‖ * s) • v :=
          funext fun s => (hd1 s).deriv
        rw [hE, hdE]
        have hA := ((((Real.hasDerivAt_sin (‖v‖ * t)).comp t (h1 t)).const_mul ‖v‖).fun_neg).smul_const b
        have hB := ((Real.hasDerivAt_cos (‖v‖ * t)).comp t (h1 t)).smul_const v
        refine (hA.fun_add hB).congr_deriv ?_
        show _ = -(‖v‖ ^ 2) • (Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v)
        rw [smul_add, smul_smul, smul_smul]
        congr 1
        · congr 1
          ring
        · congr 1
          linear_combination (Real.sin (‖v‖ * t) * ‖v‖) * hu
  -- Part 3
  · obtain ⟨c0, hc0⟩ : ∃ c, inner ℝ a b = c := ⟨_, rfl⟩
    have hba : inner ℝ b a = c0 := by rw [real_inner_comm]; exact hc0
    have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
    have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
    have hc0le : c0 ≤ 1 := by
      have := real_inner_le_norm a b
      rw [ha, hb, hc0] at this
      linarith
    rw [hc0] at hab
    have hfin : ∀ c : EuclideanSpace ℝ (Fin n), c = (2 * c0) • b - a →
        c = (2 * inner ℝ a b) • b - a ∧ ‖c‖ = 1 ∧ inner ℝ c b = inner ℝ a b := by
      intro c hc
      rw [hc0, hc]
      refine ⟨rfl, ?_, ?_⟩
      · have hsq : ‖(2 * c0) • b - a‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            haa, hbb, hc0, hba]
          ring
        refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 ?_
        rw [one_pow]
        exact hsq
      · simp only [inner_sub_left, real_inner_smul_left, hbb, hc0]
        ring
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin n), w = a - c0 • b := ⟨_, rfl⟩
    have hwb : inner ℝ b w = 0 := by
      rw [hw, inner_sub_right, real_inner_smul_right, hba, hbb]
      ring
    have hww : ‖w‖ ^ 2 = 1 - c0 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hw]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        haa, hbb, hc0, hba]
      ring
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero] at hww
      have hc1 : c0 = 1 := by nlinarith
      have hab' : a = b := by
        rw [hc1, one_smul] at hw
        have h0 : a - b = 0 := by rw [← hw]; exact hw0
        exact sub_eq_zero.1 h0
      refine ⟨0, inner_zero_right b, ?_, ?_⟩
      · rw [neg_zero, norm_zero, if_pos rfl, hab']
      · intro c
        refine hfin c ?_
        show (if ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 0 then b else _) = _
        rw [norm_zero, if_pos rfl, hc1, hab']
        module
    · have hs : 0 < ‖w‖ := norm_pos_iff.2 hw0
      obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.arccos c0 := ⟨_, rfl⟩
      have hcos : Real.cos θ = c0 := by rw [hθ]; exact Real.cos_arccos (by linarith) hc0le
      have hsin : Real.sin θ = ‖w‖ := by
        rw [hθ, Real.sin_arccos, ← hww, Real.sqrt_sq (norm_nonneg w)]
      have hθpos : 0 < θ := by
        rcases eq_or_lt_of_le (show 0 ≤ θ by rw [hθ]; exact Real.arccos_nonneg c0) with h | h
        · rw [← h, Real.sin_zero] at hsin
          exact absurd hsin.symm hs.ne'
        · exact h
      have hk : ‖w‖ / θ * (θ / ‖w‖) = 1 := by
        rw [div_mul_div_comm, mul_comm θ, div_self (mul_ne_zero hs.ne' hθpos.ne')]
      obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin n), u = (θ / ‖w‖) • w := ⟨_, rfl⟩
      have hnu : ‖u‖ = θ := by
        rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hθpos hs),
          div_mul_cancel₀ θ hs.ne']
      refine ⟨-u, ?_, ?_, ?_⟩
      · rw [inner_neg_right, hu, real_inner_smul_right, hwb, mul_zero, neg_zero]
      · rw [neg_neg, hnu, if_neg hθpos.ne', hcos, hsin, hu, smul_smul, hk, one_smul, hw]
        abel
      · intro c
        refine hfin c ?_
        show (if ‖-u‖ = 0 then b else _) = _
        rw [norm_neg, hnu, if_neg hθpos.ne', hcos, hsin, smul_neg, hu, smul_smul, hk, one_smul, hw]
        module
