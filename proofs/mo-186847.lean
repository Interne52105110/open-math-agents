import OMAStatements.S_mo_186847
import Mathlib

/-!
Part 1: an element of the set below k gives the same radius for k (ofReal is monotone).
Part 2: |x - y/a| = |y - a x| / |a|, so 1/|a| is in the set, and x = 0, y = r/2 shows that
every constant is at least 1/|a|.
Part 3: with s = r/4 and c = 1/(k+1), take f x = min x (s + c (x - s)) and
g y = max y (s + (k+1)(y - s)); they are mutually inverse, the identity on (-s, s), and
x = s, y = 2s gives |x - g y| = (k+1) s > k s = k |y - f x|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_186847.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ F p q hne k hk
    obtain ⟨k', hk'S, hk'k⟩ := exists_lt_of_csInf_lt hne hk
    obtain ⟨hk'0, r, hr, h⟩ := hk'S
    refine show 0 < k ∧ _ from ⟨lt_trans hk'0 hk'k, r, hr, fun x y hx hy => ?_⟩
    calc _ ≤ ENNReal.ofReal k' * Metric.infEDist y (F x) := h x y hx hy
      _ ≤ ENNReal.ofReal k * Metric.infEDist y (F x) := by
        gcongr
  · intro a ha
    apply IsLeast.csInf_eq
    constructor
    · show 0 < 1 / |a| ∧ ∃ r > (0 : ℝ), ∀ x y : ℝ, |x| < r → |y| < r →
        |x - y / a| ≤ 1 / |a| * |y - a * x|
      refine ⟨one_div_pos.mpr (abs_pos.mpr ha), 1, one_pos, fun x y _ _ => le_of_eq ?_⟩
      have e : x - y / a = (a * x - y) * a⁻¹ := by
        linear_combination (-x) * mul_inv_cancel₀ ha
      rw [e, abs_mul, abs_inv, abs_sub_comm (a * x) y, one_div, mul_comm]
    · intro k hk
      obtain ⟨_, r, hr, h⟩ := hk
      have h1 : |0 - r / 2 / a| ≤ k * |r / 2 - a * 0| :=
        h 0 (r / 2) (by simpa using hr) (by rw [abs_of_pos (half_pos hr)]; linarith)
      rw [zero_sub, abs_neg, mul_zero, sub_zero, abs_div, abs_of_pos (half_pos hr)] at h1
      have e2 : r / 2 / |a| = 1 / |a| * (r / 2) := by ring
      rw [e2] at h1
      nlinarith [half_pos hr]
  · intro r k hr hk
    obtain ⟨s, hs0, hs4⟩ : ∃ s : ℝ, 0 < s ∧ 4 * s = r := ⟨r / 4, by positivity, by ring⟩
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c * (k + 1) = 1 :=
      ⟨(k + 1)⁻¹, inv_pos.mpr (by linarith), inv_mul_cancel₀ (by linarith)⟩
    have hc1 : c ≤ 1 := by nlinarith [mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ k)]
    have hf1 : ∀ x, x ≤ s → min x (s + c * (x - s)) = x := fun x hx =>
      min_eq_left (by nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hx)])
    have hf2 : ∀ x, s ≤ x → min x (s + c * (x - s)) = s + c * (x - s) := fun x hx =>
      min_eq_right (by nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hx)])
    have hg1 : ∀ y, y ≤ s → max y (s + (k + 1) * (y - s)) = y := fun y hy =>
      max_eq_left (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (sub_nonneg.2 hy)])
    have hg2 : ∀ y, s ≤ y → max y (s + (k + 1) * (y - s)) = s + (k + 1) * (y - s) :=
      fun y hy =>
      max_eq_right (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (sub_nonneg.2 hy)])
    refine ⟨fun x => min x (s + c * (x - s)), fun y => max y (s + (k + 1) * (y - s)),
      by fun_prop, by fun_prop, ?_, ?_, hf1 0 hs0.le, ?_, s, 2 * s, ?_, ?_, ?_⟩
    · intro y
      dsimp only
      rcases le_total y s with hy | hy
      · rw [hg1 y hy, hf1 y hy]
      · have hk1 : (0 : ℝ) ≤ k + 1 := by linarith
        have hsy : s ≤ s + (k + 1) * (y - s) := by nlinarith [mul_nonneg hk1 (sub_nonneg.2 hy)]
        rw [hg2 y hy, hf2 _ hsy]
        linear_combination (y - s) * hc
    · intro x
      dsimp only
      rcases le_total x s with hx | hx
      · rw [hf1 x hx, hg1 x hx]
      · rw [hf2 x hx, hg2 _ (by nlinarith [mul_nonneg hc0.le (sub_nonneg.2 hx)])]
        linear_combination (x - s) * hc
    · apply IsLeast.csInf_eq
      constructor
      · show 0 < (1 : ℝ) ∧ ∃ r > (0 : ℝ), ∀ x y : ℝ, |x| < r → |y| < r →
          |x - max y (s + (k + 1) * (y - s))| ≤ 1 * |y - min x (s + c * (x - s))|
        refine ⟨one_pos, s, hs0, fun x y hx hy => ?_⟩
        rw [hg1 y (abs_lt.1 hy).2.le, hf1 x (abs_lt.1 hx).2.le, one_mul, abs_sub_comm]
      · intro k' hk'
        obtain ⟨_, r', hr', h⟩ := hk'
        have ht : 0 < min r' s := lt_min hr' hs0
        have h1 : |0 - max (min r' s / 2) (s + (k + 1) * (min r' s / 2 - s))| ≤
            k' * |min r' s / 2 - min 0 (s + c * (0 - s))| :=
          h 0 (min r' s / 2) (by simpa using hr')
            (by rw [abs_of_pos (half_pos ht)]; linarith [min_le_left r' s])
        rw [hg1 _ (by linarith [min_le_right r' s]), hf1 0 hs0.le, zero_sub, abs_neg, sub_zero,
          abs_of_pos (half_pos ht)] at h1
        nlinarith [half_pos ht]
    · rw [abs_of_pos hs0]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
    · show k * |2 * s - min s (s + c * (s - s))| < |s - max (2 * s) (s + (k + 1) * (2 * s - s))|
      rw [hf1 s le_rfl, hg2 (2 * s) (by linarith)]
      have e1 : 2 * s - s = s := by ring
      have e2 : s - (s + (k + 1) * (2 * s - s)) = -((k + 1) * s) := by ring
      rw [e2, e1, abs_neg, abs_of_pos hs0, abs_of_pos (mul_pos (by linarith) hs0)]
      nlinarith
