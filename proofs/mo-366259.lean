import OMAStatements.S_mo_366259
import Mathlib

/-! First part: `c x = x ^ 2`. Differentiating `u' ^ 2 + x ^ 2 * u = 1` at a zero of `u'` gives
`2 * x * u x = 0`, which contradicts `x ^ 2 * u x = 1`; so `u'` has a constant sign, say `u' > 0`
(otherwise replace `u` by `x ↦ u (-x)`). Then `u` is monotone and `u y ≤ 1 / y ^ 2` forces `u ≤ 0`,
hence `u' ≥ 1`, hence `u (1 - u 0) ≥ 1 > 0`, a contradiction.
Second part: `u' ^ 2 = 1` and continuity give `u'` of constant sign, so `u` is strictly monotone
and cannot be periodic. -/

theorem OMA.solution : type_of% @OMA.S_mo_366259.main := by
  have sign : ∀ g : ℝ → ℝ, Continuous g → (∀ x, g x ≠ 0) →
      (∀ x, 0 < g x) ∨ (∀ x, g x < 0) := by
    intro g hg hne
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.1 hcon
    obtain ⟨a, ha⟩ := not_forall.1 h1
    obtain ⟨b, hb⟩ := not_forall.1 h2
    have ha' : g a < 0 := lt_of_le_of_ne (not_lt.1 ha) (hne a)
    have hb' : 0 < g b := lt_of_le_of_ne (not_lt.1 hb) (hne b).symm
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (a := a) (b := b) hg.continuousOn
      (Set.mem_uIcc.2 (Or.inl ⟨ha'.le, hb'.le⟩))
    exact hne c hc
  have key : ∀ u : ℝ → ℝ, Differentiable ℝ u → (∀ x, 0 < deriv u x) →
      (∀ x, deriv u x ^ 2 + x ^ 2 * u x = 1) → False := by
    intro u hd hpos hu
    have hmono : Monotone u := monotone_of_deriv_nonneg hd (fun x => (hpos x).le)
    have hle : ∀ x, u x ≤ 0 := by
      intro x
      by_contra hx'
      have hx : 0 < u x := not_le.1 hx'
      obtain ⟨y, hy⟩ : ∃ y, y = |x| + 1 + 1 / u x := ⟨_, rfl⟩
      have ht : 1 / u x * u x = 1 := one_div_mul_cancel hx.ne'
      have htp : 0 < 1 / u x := one_div_pos.2 hx
      have hy1 : 1 ≤ y := by
        rw [hy]
        linarith [abs_nonneg x]
      have hyx : x ≤ y := by
        rw [hy]
        linarith [le_abs_self x]
      have a3 : 1 < y * u x := by
        have e : y * u x = (|x| + 1) * u x + 1 := by rw [hy, add_mul, ht]
        have hm := mul_pos (by positivity : (0 : ℝ) < |x| + 1) hx
        linarith
      have a1 : y ^ 2 * u x ≤ y ^ 2 * u y := mul_le_mul_of_nonneg_left (hmono hyx) (sq_nonneg y)
      have a2 : y * u x ≤ y ^ 2 * u x := by
        nlinarith [mul_nonneg (sub_nonneg.2 hy1) (mul_nonneg (le_trans zero_le_one hy1) hx.le)]
      nlinarith [sq_nonneg (deriv u y), hu y]
    have hge : ∀ x, 1 ≤ deriv u x := by
      intro x
      have h1 := hu x
      have h2 := hle x
      have h3 := hpos x
      by_contra hlt'
      have hlt : deriv u x < 1 := not_le.1 hlt'
      nlinarith [mul_nonneg (sq_nonneg x) (neg_nonneg.2 h2), mul_pos h3 (sub_pos.2 hlt)]
    have hg : ∀ x, HasDerivAt (fun y => u y - y) (deriv u x - 1) x :=
      fun x => (hd x).hasDerivAt.sub (hasDerivAt_id' x)
    have hgm : Monotone (fun y => u y - y) :=
      monotone_of_deriv_nonneg (fun x => (hg x).differentiableAt) (fun x => by
        rw [(hg x).deriv]
        linarith [hge x])
    have h0 : u 0 - 0 ≤ u (1 - u 0) - (1 - u 0) :=
      hgm (show (0 : ℝ) ≤ 1 - u 0 by linarith [hle 0])
    have h1 := hle (1 - u 0)
    linarith
  refine ⟨⟨fun x => x ^ 2, contDiff_id.pow 2, ?_⟩, ?_⟩
  · rintro ⟨u, hu3, hu⟩
    have hu' : ∀ x, deriv u x ^ 2 + x ^ 2 * u x = 1 := hu
    have hd : Differentiable ℝ u := hu3.differentiable (by norm_num)
    have hd2c : ContDiff ℝ 2 (deriv u) :=
      ContDiff.deriv' (n := 2) (by rw [two_add_one_eq_three]; exact hu3)
    have hd2 : Differentiable ℝ (deriv u) := hd2c.differentiable (by norm_num)
    have hne : ∀ x, deriv u x ≠ 0 := by
      intro x hx0
      have h1 : HasDerivAt (deriv u) (deriv (deriv u) x) x := (hd2 x).hasDerivAt
      have h2 : HasDerivAt u (deriv u x) x := (hd x).hasDerivAt
      have h3 := (h1.mul h1).add (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).mul h2)
      have h4 : HasDerivAt (fun y => deriv u y * deriv u y + y * y * u y) _ x := h3
      have hc : (fun y => deriv u y * deriv u y + y * y * u y) = fun _ => (1 : ℝ) := by
        funext y
        rw [← hu' y]
        ring
      rw [hc] at h4
      have h5 := h4.unique (hasDerivAt_const x (1 : ℝ))
      rw [hx0] at h5
      have h6 := hu' x
      rw [hx0] at h6
      have h7 : x * u x = 0 := by linarith
      have h8 : x ^ 2 * u x = 0 := by rw [pow_two, mul_assoc, h7, mul_zero]
      rw [h8] at h6
      norm_num at h6
    rcases sign (deriv u) hd2.continuous hne with hpos | hneg
    · exact key u hd hpos hu'
    · refine key (fun x => u (-x)) (hd.comp differentiable_id.neg) ?_ ?_
      · intro x
        rw [deriv_comp_neg]
        linarith [hneg (-x)]
      · intro x
        rw [deriv_comp_neg]
        have h9 := hu' (-x)
        nlinarith
  · rintro ⟨u, hu3, hper, hu⟩
    have hcont : Continuous (deriv u) :=
      (ContDiff.deriv' (n := 2) (by rw [two_add_one_eq_three]; exact hu3)).continuous
    have hne : ∀ x, deriv u x ≠ 0 := by
      intro x hx0
      have h1 := hu x
      rw [hx0] at h1
      norm_num at h1
    have h01 : u (0 + 1) = u 0 := hper 0
    rcases sign (deriv u) hcont hne with hpos | hneg
    · have h2 := strictMono_of_deriv_pos hpos (show (0 : ℝ) < 0 + 1 by norm_num)
      linarith
    · have h2 := strictAnti_of_deriv_neg hneg (show (0 : ℝ) < 0 + 1 by norm_num)
      linarith
