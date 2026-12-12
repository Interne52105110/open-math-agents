import OMAStatements.S_mo_350163
import Mathlib

/-!
On `[L, U]` (with `L > 0`) the derivative of `value` is `∑ term i x`, and each `term i x`
lies between its values at `L` and `U` (a constant times a monotone power), so the
derivative lies in `[1 - q, 1 + q]`. Hence `x ↦ x - value x` is `q`-Lipschitz on `[L, U]`.
A root exists by the intermediate value theorem and is unique by the Lipschitz bound.
The clamp to `[L, U]` is `1`-Lipschitz and fixes the root, so `step` contracts by `q`;
induction on `n` concludes.
-/

open OMA.S_mo_350163 in
theorem OMA.solution : type_of% @OMA.S_mo_350163.main := by
  intro a k e L U q hL hLU hq0 hq1 hvL hvU hmin hmax
  have hbet : ∀ (m A X B : ℝ), ((A ≤ X ∧ X ≤ B) ∨ (B ≤ X ∧ X ≤ A)) →
      min (m * A) (m * B) ≤ m * X ∧ m * X ≤ max (m * A) (m * B) := by
    intro m A X B h
    rcases le_total 0 m with hm | hm
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨min_le_iff.2 (Or.inl (mul_le_mul_of_nonneg_left h1 hm)),
          le_max_iff.2 (Or.inr (mul_le_mul_of_nonneg_left h2 hm))⟩
      · exact ⟨min_le_iff.2 (Or.inr (mul_le_mul_of_nonneg_left h1 hm)),
          le_max_iff.2 (Or.inl (mul_le_mul_of_nonneg_left h2 hm))⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨min_le_iff.2 (Or.inr (mul_le_mul_of_nonpos_left h2 hm)),
          le_max_iff.2 (Or.inl (mul_le_mul_of_nonpos_left h1 hm))⟩
      · exact ⟨min_le_iff.2 (Or.inl (mul_le_mul_of_nonpos_left h2 hm)),
          le_max_iff.2 (Or.inr (mul_le_mul_of_nonpos_left h1 hm))⟩
  have hterm : ∀ x ∈ Set.Icc L U, ∀ i,
      min (OMA.S_mo_350163.term a k i L) (OMA.S_mo_350163.term a k i U) ≤
        OMA.S_mo_350163.term a k i x ∧
      OMA.S_mo_350163.term a k i x ≤
        max (OMA.S_mo_350163.term a k i L) (OMA.S_mo_350163.term a k i U) := by
    intro x hx i
    have hx0 : 0 < x := lt_of_lt_of_le hL hx.1
    apply hbet (a i * k i) (L ^ (k i - 1)) (x ^ (k i - 1)) (U ^ (k i - 1))
    rcases le_total 0 (k i - 1) with hp | hp
    · exact Or.inl ⟨Real.rpow_le_rpow hL.le hx.1 hp, Real.rpow_le_rpow hx0.le hx.2 hp⟩
    · exact Or.inr ⟨Real.rpow_le_rpow_of_nonpos hx0 hx.2 hp,
        Real.rpow_le_rpow_of_nonpos hL hx.1 hp⟩
  have hD : ∀ x ∈ Set.Icc L U, 1 - q ≤ ∑ i, OMA.S_mo_350163.term a k i x ∧
      ∑ i, OMA.S_mo_350163.term a k i x ≤ 1 + q := by
    intro x hx
    constructor
    · exact hmin.trans (Finset.sum_le_sum fun i _ => (hterm x hx i).1)
    · exact (Finset.sum_le_sum fun i _ => (hterm x hx i).2).trans hmax
  have hval : ∀ x : ℝ, 0 < x →
      HasDerivAt (value a k e) (∑ i, OMA.S_mo_350163.term a k i x) x := by
    intro x hx
    have hs : HasDerivAt (fun y => ∑ i, a i * y ^ k i)
        (∑ i, a i * (k i * x ^ (k i - 1))) x :=
      HasDerivAt.fun_sum fun i _ =>
        (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (a i)
    have h2 := hs.add_const e
    exact h2.congr_deriv (Finset.sum_congr rfl fun i _ => by
      show a i * (k i * x ^ (k i - 1)) = a i * k i * x ^ (k i - 1)
      ring)
  have hderiv : ∀ x ∈ Set.Icc L U, HasDerivWithinAt (fun y => y - value a k e y)
      (1 - ∑ i, OMA.S_mo_350163.term a k i x) (Set.Icc L U) x := fun x hx =>
    ((hasDerivAt_id' x).sub (hval x (lt_of_lt_of_le hL hx.1))).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc L U, ‖1 - ∑ i, OMA.S_mo_350163.term a k i x‖ ≤ q := by
    intro x hx
    obtain ⟨h1, h2⟩ := hD x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith
    · linarith
  have hlip : ∀ x ∈ Set.Icc L U, ∀ y ∈ Set.Icc L U,
      |(y - value a k e y) - (x - value a k e x)| ≤ q * |y - x| := by
    intro x hx y hy
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_Icc L U) hx hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact this
  have hcont : ContinuousOn (value a k e) (Set.Icc L U) := fun x hx =>
    (hval x (lt_of_lt_of_le hL hx.1)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hLU hcont ⟨hvL, hvU⟩
  have huniq : ∀ y ∈ Set.Icc L U, value a k e y = 0 → y = r := by
    intro y hy hy0
    have h := hlip r hr y hy
    rw [hy0, hr0, sub_zero, sub_zero] at h
    have h3 : |y - r| ≤ 0 := by nlinarith [abs_nonneg (y - r)]
    have h4 := abs_nonpos_iff.1 h3
    linarith
  have hr' : max L (min U r) = r := by rw [min_eq_right hr.2, max_eq_right hr.1]
  have hclamp : ∀ w, |max L (min U w) - r| ≤ |w - r| := by
    intro w
    have h1 := abs_max_sub_max_le_abs (min U w) (min U r) L
    have h2 := abs_min_sub_min_le_max U w U r
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h2
    rw [max_comm (min U w) L, max_comm (min U r) L, hr'] at h1
    exact h1.trans h2
  have hstepIcc : ∀ z, step a k e L U z ∈ Set.Icc L U := fun z =>
    ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩
  have hcontr : ∀ x ∈ Set.Icc L U, |step a k e L U x - r| ≤ q * |x - r| := by
    intro x hx
    have h := hlip r hr x hx
    rw [hr0, sub_zero] at h
    exact (hclamp _).trans h
  have key : ∀ n : ℕ, ∀ x ∈ Set.Icc L U, (step a k e L U)^[n] x ∈ Set.Icc L U ∧
      |(step a k e L U)^[n] x - r| ≤ q ^ n * |x - r| := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact ⟨hx, by rw [pow_zero, one_mul]; exact le_rfl⟩
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      obtain ⟨h1, h2⟩ := ih _ (hstepIcc x)
      refine ⟨h1, ?_⟩
      calc _ ≤ q ^ n * |step a k e L U x - r| := h2
        _ ≤ q ^ n * (q * |x - r|) :=
          mul_le_mul_of_nonneg_left (hcontr x hx) (pow_nonneg hq0 n)
        _ = q ^ (n + 1) * |x - r| := by ring
  exact ⟨r, hr, hr0, huniq, fun x hx n => key n x hx⟩
