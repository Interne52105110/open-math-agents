import OMAStatements.S_mo_82502
import Mathlib

/-!
With `u = b + c t` one computes `rad' = u / rad`, `ash' = 1 / rad`, `f' = ash`, `g' = rad`,
hence `d/dt pos = vel` and `d/dt vel = acc` for every `t`. The explicit formulas then give a
solution (backward direction), and conversely `v - vel` and `x - (v₀ - vel 0) t - pos` have
zero derivative on `[0, T]`, hence are constant there (forward direction).
-/

open OMA.S_mo_82502 in
theorem OMA.solution : type_of% @OMA.S_mo_82502.main := by
  intro r s c b T x₀ v₀ x₁ v₁ hc0 hT
  have hc : c ≠ 0 := hc0.ne'
  have hRpos : ∀ u, 0 < rad u := fun u => Real.sqrt_pos.2 (by positivity)
  have hRsq : ∀ u, rad u ^ 2 = 1 + u ^ 2 := fun u => Real.sq_sqrt (by positivity)
  have hupos : ∀ u, 0 < u + rad u := by
    intro u
    have h1 : |u| < rad u := (Real.lt_sqrt (abs_nonneg u)).2 (by rw [sq_abs]; linarith)
    linarith [neg_abs_le u]
  have hrad : ∀ u, HasDerivAt rad (u / rad u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u :=
      ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2))
        (2 * u / (2 * Real.sqrt (1 + u ^ 2))) u := h1.sqrt (by positivity)
    exact h2.congr_deriv (mul_div_mul_left _ _ two_ne_zero)
  have hash : ∀ u, HasDerivAt ash (1 / rad u) u := by
    intro u
    have h3 : HasDerivAt (fun t : ℝ => Real.log (t + rad t))
        ((1 + u / rad u) / (u + rad u)) u :=
      ((hasDerivAt_id' u).add (hrad u)).log (hupos u).ne'
    refine h3.congr_deriv ?_
    rw [div_eq_iff (hupos u).ne']
    linear_combination (-1 : ℝ) * inv_mul_cancel₀ (hRpos u).ne'
  have hf : ∀ u, HasDerivAt f (ash u) u := by
    intro u
    have h : HasDerivAt (fun t : ℝ => t * ash t - rad t)
        (1 * ash u + u * (1 / rad u) - u / rad u) u :=
      ((hasDerivAt_id' u).mul (hash u)).sub (hrad u)
    exact h.congr_deriv (by ring)
  have hg : ∀ u, HasDerivAt g (rad u) u := by
    intro u
    have h : HasDerivAt (fun t : ℝ => (t * rad t + ash t) / 2)
        ((1 * rad u + u * (u / rad u) + 1 / rad u) / 2) u :=
      (((hasDerivAt_id' u).mul (hrad u)).add (hash u)).div_const 2
    refine h.congr_deriv ?_
    linear_combination (-(rad u)⁻¹ / 2) * hRsq u + (rad u / 2) * inv_mul_cancel₀ (hRpos u).ne'
  have hu : ∀ t, HasDerivAt (fun t => b + c * t) c t := by
    intro t
    have := ((hasDerivAt_id' t).const_mul c).const_add b
    rwa [mul_one] at this
  have hvel : ∀ t, HasDerivAt (vel r s c b) (acc r s c b t) t := by
    intro t
    have h := ((((hash (b + c * t)).comp t (hu t)).const_mul r).add
      (((hrad (b + c * t)).comp t (hu t)).const_mul s)).div_const c
    have key : acc r s c b t = (r * (1 / rad (b + c * t) * c) +
        s * ((b + c * t) / rad (b + c * t) * c)) / c := by
      show (r + s * (b + c * t)) / rad (b + c * t) = _
      rw [div_eq_div_iff (hRpos _).ne' hc]
      linear_combination (-(r * c + s * (b + c * t) * c)) * inv_mul_cancel₀ (hRpos (b + c * t)).ne'
    rw [key]
    exact h
  have hpos : ∀ t, HasDerivAt (pos r s c b) (vel r s c b t) t := by
    intro t
    have h := ((((hf (b + c * t)).comp t (hu t)).const_mul r).add
      (((hg (b + c * t)).comp t (hu t)).const_mul s)).div_const (c ^ 2)
    have key : vel r s c b t = (r * (ash (b + c * t) * c) +
        s * (rad (b + c * t) * c)) / c ^ 2 := by
      show (r * ash (b + c * t) + s * rad (b + c * t)) / c = _
      rw [div_eq_div_iff hc (pow_ne_zero 2 hc)]
      ring
    rw [key]
    exact h
  constructor
  · rintro ⟨x, v, hx0, hv0, hxT, hvT, hd⟩
    have hcv : ContinuousOn (fun t => v t - vel r s c b t) (Set.Icc 0 T) :=
      fun t ht => ((hd t ht).2.sub (hvel t)).continuousAt.continuousWithinAt
    have hdv : ∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun t => v t - vel r s c b t) 0 (Set.Ici t) t := by
      intro t ht
      have := ((hd t (Set.Ico_subset_Icc_self ht)).2.sub (hvel t)).hasDerivWithinAt
        (s := Set.Ici t)
      rwa [sub_self] at this
    have hv : ∀ t ∈ Set.Icc 0 T, v t - vel r s c b t = v 0 - vel r s c b 0 :=
      constant_of_has_deriv_right_zero hcv hdv
    have hcx : ContinuousOn (fun t => x t - (v₀ - vel r s c b 0) * t - pos r s c b t)
        (Set.Icc 0 T) :=
      fun t ht => (((hd t ht).1.sub ((hasDerivAt_id' t).const_mul _)).sub
        (hpos t)).continuousAt.continuousWithinAt
    have hdx : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt
        (fun t => x t - (v₀ - vel r s c b 0) * t - pos r s c b t) 0 (Set.Ici t) t := by
      intro t ht
      have htt := Set.Ico_subset_Icc_self ht
      have hvt := hv t htt
      have := (((hd t htt).1.sub ((hasDerivAt_id' t).const_mul (v₀ - vel r s c b 0))).sub
        (hpos t)).hasDerivWithinAt (s := Set.Ici t)
      exact this.congr_deriv (by linarith)
    have hx : ∀ t ∈ Set.Icc 0 T, x t - (v₀ - vel r s c b 0) * t - pos r s c b t =
        x 0 - (v₀ - vel r s c b 0) * 0 - pos r s c b 0 :=
      constant_of_has_deriv_right_zero hcx hdx
    have hTm : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
    have h1 := hv T hTm
    have h2 := hx T hTm
    constructor
    · linarith
    · linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => x₀ + (v₀ - vel r s c b 0) * t + pos r s c b t - pos r s c b 0,
      fun t => v₀ + vel r s c b t - vel r s c b 0, by beta_reduce; ring, by beta_reduce; ring, by rw [h2], by rw [h1],
      fun t _ => ⟨?_, ?_⟩⟩
    · have := ((((hasDerivAt_id' t).const_mul (v₀ - vel r s c b 0)).const_add x₀).add
        (hpos t)).sub_const (pos r s c b 0)
      exact this.congr_deriv (by ring)
    · have := ((hvel t).const_add v₀).sub_const (vel r s c b 0)
      exact this
