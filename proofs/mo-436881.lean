import OMAStatements.S_mo_436881
import Mathlib

/-!
A time independent separated solution `u = φ(x) φ(y)`. Put `a = max (x-1) 0`,
`b = max (-x-1) 0` (one of them vanishes) and `φ = 1 - 2(a³+b³) + (a⁴+b⁴)`, a `C²` function
equal to `1` on `[-1,1]` and to `(1-s)(1+s+s²-s³)` with `s = |x| - 1` on `[1,2]`, so it
vanishes at `±2`. Then `φ'' = -12 s (1-s) = q φ` on `(-2,2)` with the continuous function
`q = -12 c / (1+c+c²-c³)`, `c = min (a+b) 1`, and the potential is `p(x,y) = q x + q y`.
The gradient vanishes on the inner square, where `u = 1`.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_436881.main := by
  have hσ : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => max y 0 ^ (m + 1)) (((m : ℝ) + 1) * max x 0 ^ m) x := by
    intro m hm x
    rcases lt_trichotomy x 0 with h | h | h
    · have hz : ((m : ℝ) + 1) * max x 0 ^ m = 0 := by
        rw [max_eq_right h.le, zero_pow (by omega), mul_zero]
      rw [hz]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [max_eq_right (le_of_lt hy), zero_pow (by omega)]
    · subst h
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun w => ?_)).trans_isLittleO
        (Asymptotics.isLittleO_pow_id (by omega : 1 < m + 1))
      rw [zero_add, max_self, zero_pow (by omega : m ≠ 0), zero_pow (by omega : m + 1 ≠ 0),
        mul_zero, smul_zero, sub_zero, sub_zero, one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total w 0 with hw | hw
      · rw [max_eq_right hw, abs_zero]
        exact abs_nonneg w
      · rw [max_eq_left hw]
    · refine ((hasDerivAt_pow (m + 1) x).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds h] with y hy
        rw [max_eq_left (le_of_lt hy)]
      · rw [max_eq_left h.le, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hA : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => max (y - 1) 0 ^ (m + 1)) (((m : ℝ) + 1) * max (x - 1) 0 ^ m) x := by
    intro m hm x
    have := (hσ m hm (x - 1)).comp x ((hasDerivAt_id' x).sub_const 1)
    rwa [mul_one] at this
  have hB : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => max (-y - 1) 0 ^ (m + 1))
        (-(((m : ℝ) + 1) * max (-x - 1) 0 ^ m)) x := by
    intro m hm x
    have := (hσ m hm (-x - 1)).comp x ((hasDerivAt_id' x).neg.sub_const 1)
    rwa [mul_neg, mul_one] at this
  let fa : ℝ → ℝ := fun y => max (y - 1) 0
  let fb : ℝ → ℝ := fun y => max (-y - 1) 0
  let φ : ℝ → ℝ := fun y => 1 - 2 * (fa y ^ 3 + fb y ^ 3) + (fa y ^ 4 + fb y ^ 4)
  let φ1 : ℝ → ℝ := fun y => -6 * fa y ^ 2 + 4 * fa y ^ 3 + 6 * fb y ^ 2 - 4 * fb y ^ 3
  let φ2 : ℝ → ℝ := fun y => -12 * fa y + 12 * fa y ^ 2 - 12 * fb y + 12 * fb y ^ 2
  have hφ : ∀ x, HasDerivAt φ (φ1 x) x := by
    intro x
    have := ((hasDerivAt_const x (1 : ℝ)).sub
      (((hA 2 (by norm_num) x).add (hB 2 (by norm_num) x)).const_mul 2)).add
      ((hA 3 (by norm_num) x).add (hB 3 (by norm_num) x))
    refine this.congr_deriv ?_
    show _ = -6 * max (x - 1) 0 ^ 2 + 4 * max (x - 1) 0 ^ 3 + 6 * max (-x - 1) 0 ^ 2
      - 4 * max (-x - 1) 0 ^ 3
    push_cast
    ring
  have hφ1 : ∀ x, HasDerivAt φ1 (φ2 x) x := by
    intro x
    have := ((((hA 1 le_rfl x).const_mul (-6)).add ((hA 2 (by norm_num) x).const_mul 4)).add
      ((hB 1 le_rfl x).const_mul 6)).sub ((hB 2 (by norm_num) x).const_mul 4)
    refine this.congr_deriv ?_
    show _ = -12 * max (x - 1) 0 + 12 * max (x - 1) 0 ^ 2 - 12 * max (-x - 1) 0
      + 12 * max (-x - 1) 0 ^ 2
    push_cast
    ring
  let q : ℝ → ℝ := fun x => -12 * min (fa x + fb x) 1 /
    (1 + min (fa x + fb x) 1 + min (fa x + fb x) 1 ^ 2 - min (fa x + fb x) 1 ^ 3)
  have key2 : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α * β = 0 → α + β < 1 →
      -12 * α + 12 * α ^ 2 - 12 * β + 12 * β ^ 2 =
        (-12 * min (α + β) 1 / (1 + min (α + β) 1 + min (α + β) 1 ^ 2 - min (α + β) 1 ^ 3)) *
          (1 - 2 * (α ^ 3 + β ^ 3) + (α ^ 4 + β ^ 4)) := by
    intro α β hα hβ hαβ hs
    have hs' : 0 ≤ α + β := add_nonneg hα hβ
    rw [min_eq_left hs.le]
    have hD : 0 < 1 + (α + β) + (α + β) ^ 2 - (α + β) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hs' hs') (sub_nonneg.2 hs.le)]
    rw [div_mul_eq_mul_div, eq_div_iff hD.ne']
    rcases mul_eq_zero.1 hαβ with h | h <;> subst h <;> ring
  have hq : ∀ x ∈ Ioo (-2 : ℝ) 2, φ2 x = q x * φ x := by
    intro x hx
    have hab : fa x * fb x = 0 ∧ fa x + fb x < 1 := by
      have ha0 : 0 ≤ fa x := le_max_right _ _
      have hb0 : 0 ≤ fb x := le_max_right _ _
      rcases le_total 0 x with h0 | h0
      · have hb : fb x = 0 := max_eq_right (by linarith)
        have ha1 : fa x < 1 := max_lt (by linarith [hx.2]) (by norm_num)
        rw [hb]
        exact ⟨mul_zero _, by linarith⟩
      · have ha : fa x = 0 := max_eq_right (by linarith)
        have hb1 : fb x < 1 := max_lt (by linarith [hx.1]) (by norm_num)
        rw [ha]
        exact ⟨zero_mul _, by linarith⟩
    exact key2 (fa x) (fb x) (le_max_right _ _) (le_max_right _ _) hab.1 hab.2
  have hc : Continuous (fun x => min (fa x + fb x) 1) :=
    ((((continuous_id.sub continuous_const).max continuous_const).add
      ((continuous_id.neg.sub continuous_const).max continuous_const)).min continuous_const)
  have hDpos : ∀ x, 0 < 1 + min (fa x + fb x) 1 + min (fa x + fb x) 1 ^ 2 -
      min (fa x + fb x) 1 ^ 3 := by
    intro x
    have h0 : 0 ≤ min (fa x + fb x) 1 :=
      le_min (add_nonneg (le_max_right _ _) (le_max_right _ _)) zero_le_one
    have h1 : min (fa x + fb x) 1 ≤ 1 := min_le_right _ _
    nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  have hqc : Continuous q :=
    (continuous_const.mul hc).div (((continuous_const.add hc).add (hc.pow 2)).sub (hc.pow 3))
      fun x => (hDpos x).ne'
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hdx : ∀ (u : ℝ → ℝ → ℝ → ℝ), u = (fun x y _ => φ x * φ y) →
      ∀ z y t, OMA.S_mo_436881.dx u z y t = φ1 z * φ y := by
    rintro u rfl z y t
    exact ((hφ z).mul_const (φ y)).deriv
  have hdy : ∀ (u : ℝ → ℝ → ℝ → ℝ), u = (fun x y _ => φ x * φ y) →
      ∀ x z t, OMA.S_mo_436881.dy u x z t = φ x * φ1 z := by
    rintro u rfl x z t
    exact ((hφ z).const_mul (φ x)).deriv
  have hφm : φ (-2) = 0 := by
    show 1 - 2 * (max ((-2 : ℝ) - 1) 0 ^ 3 + max (-(-2 : ℝ) - 1) 0 ^ 3) +
      (max ((-2 : ℝ) - 1) 0 ^ 4 + max (-(-2 : ℝ) - 1) 0 ^ 4) = 0
    rw [max_eq_right (by norm_num), max_eq_left (by norm_num)]
    norm_num
  have hφp : φ 2 = 0 := by
    show 1 - 2 * (max ((2 : ℝ) - 1) 0 ^ 3 + max (-(2 : ℝ) - 1) 0 ^ 3) +
      (max ((2 : ℝ) - 1) 0 ^ 4 + max (-(2 : ℝ) - 1) 0 ^ 4) = 0
    rw [max_eq_left (by norm_num), max_eq_right (by norm_num)]
    norm_num
  have hin : ∀ x ∈ Ioo (-1 : ℝ) 1, fa x = 0 ∧ fb x = 0 := fun x hx =>
    ⟨max_eq_right (by linarith [hx.2]), max_eq_right (by linarith [hx.1])⟩
  have hφ1z : ∀ x ∈ Ioo (-1 : ℝ) 1, φ1 x = 0 := by
    intro x hx
    show -6 * fa x ^ 2 + 4 * fa x ^ 3 + 6 * fb x ^ 2 - 4 * fb x ^ 3 = 0
    rw [(hin x hx).1, (hin x hx).2]
    ring
  have hφo : ∀ x ∈ Ioo (-1 : ℝ) 1, φ x = 1 := by
    intro x hx
    show 1 - 2 * (fa x ^ 3 + fb x ^ 3) + (fa x ^ 4 + fb x ^ 4) = 1
    rw [(hin x hx).1, (hin x hx).2]
    ring
  refine ⟨fun z => q z.1 + q z.2, fun x y _ => φ x * φ y, fun x y => φ x * φ y,
    (hqc.comp continuous_fst).add (hqc.comp continuous_snd),
    (hφc.comp continuous_fst).mul (hφc.comp (continuous_fst.comp continuous_snd)), ?_,
    fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro x y t hx hy _
    have hdx' := hdx _ rfl
    have hdy' := hdy _ rfl
    have e1 : (fun z => OMA.S_mo_436881.dx (fun x y _ => φ x * φ y) z y t) =
        fun z => φ1 z * φ y := funext fun z => hdx' z y t
    have e2 : (fun z => OMA.S_mo_436881.dy (fun x y _ => φ x * φ y) x z t) =
        fun z => φ x * φ1 z := funext fun z => hdy' x z t
    refine ⟨differentiableAt_const _, ((hφ x).mul_const (φ y)).differentiableAt,
      ((hφ y).const_mul (φ x)).differentiableAt, ?_, ?_, ?_⟩
    · rw [e1]
      exact ((hφ1 x).mul_const (φ y)).differentiableAt
    · rw [e2]
      exact ((hφ1 y).const_mul (φ x)).differentiableAt
    · have h0 : deriv (fun _ : ℝ => φ x * φ y) t = 0 := deriv_const t _
      have hxx : OMA.S_mo_436881.dx (OMA.S_mo_436881.dx (fun x y _ => φ x * φ y)) x y t =
          φ2 x * φ y := by
        show deriv (fun z => OMA.S_mo_436881.dx (fun x y _ => φ x * φ y) z y t) x = _
        rw [e1]
        exact ((hφ1 x).mul_const (φ y)).deriv
      have hyy : OMA.S_mo_436881.dy (OMA.S_mo_436881.dy (fun x y _ => φ x * φ y)) x y t =
          φ x * φ2 y := by
        show deriv (fun z => OMA.S_mo_436881.dy (fun x y _ => φ x * φ y) x z t) y = _
        rw [e2]
        exact ((hφ1 y).const_mul (φ x)).deriv
      show deriv (fun _ : ℝ => φ x * φ y) t - (OMA.S_mo_436881.dx
        (OMA.S_mo_436881.dx (fun x y _ => φ x * φ y)) x y t + OMA.S_mo_436881.dy
        (OMA.S_mo_436881.dy (fun x y _ => φ x * φ y)) x y t) + (q x + q y) * (φ x * φ y) = 0
      rw [h0, hxx, hyy, hq x hx, hq y hy]
      ring
  · intro x y t hx hy _ h
    show φ x * φ y = 0
    rcases h with rfl | rfl | rfl | rfl
    · rw [hφm, zero_mul]
    · rw [hφp, zero_mul]
    · rw [hφm, mul_zero]
    · rw [hφp, mul_zero]
  · intro x y t hx hy _ a' b' _
    rw [hdx _ rfl, hdy _ rfl, hφ1z x hx, hφ1z y hy]
    ring
  · intro x y hx hy
    show φ x * φ y = 1
    rw [hφo x hx, hφo y hy, one_mul]
