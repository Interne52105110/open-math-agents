import OMAStatements.S_mo_464394
import Mathlib

/-!
Part (1): the c-terms cancel in the Romberg combination, so the error is (4/3) e1 - (1/3) e2,
bounded by (4/3) K h^4/16 + (1/3) K h^4. Part (2): approx h x = x.1 h^2 min 1 (|x.2.1| h^2),
F = 0, G x = x.1; the Romberg error at (1, q, 0) is -q h^4/4 with q arbitrarily large.
-/

theorem OMA.solution : type_of% @OMA.S_mo_464394.main := by
  constructor
  · intro A F approx c x h K hh hs
    have h1 := hs (h / 2) (by positivity) (by linarith)
    have h2 := hs h hh le_rfl
    have e1 : (h / 2) ^ 2 = h ^ 2 / 4 := by ring
    have e2 : (h / 2) ^ 4 = h ^ 4 / 16 := by ring
    rw [e1, e2] at h1
    obtain ⟨a1, b1⟩ := abs_le.mp h1
    obtain ⟨a2, b2⟩ := abs_le.mp h2
    unfold OMA.S_mo_464394.romberg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨fun _ => 0, fun h x => x.1 * h ^ 2 * min 1 (|x.2.1| * h ^ 2), fun x => x.1,
      fun x => Iff.rfl, ?_, ?_, ?_⟩
    · intro x h _
      show |x.1 * h ^ 2 * min 1 (|x.2.1| * h ^ 2) - 0| ≤ h ^ 2 * |x.1|
      have hm0 : 0 ≤ min 1 (|x.2.1| * h ^ 2) := le_min zero_le_one (by positivity)
      have hm1 : min 1 (|x.2.1| * h ^ 2) ≤ 1 := min_le_left _ _
      rw [sub_zero, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_nonneg hm0]
      have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0:ℝ) ≤ |x.1| * h ^ 2)
      linarith
    · intro x
      refine ⟨0, x.1 * |x.2.1|, min 1 (1 / (|x.2.1| + 1)), lt_min one_pos (by positivity), ?_⟩
      intro h hh hδ
      have ha : h < 1 := lt_of_lt_of_le hδ (min_le_left _ _)
      have hb : h < 1 / (|x.2.1| + 1) := lt_of_lt_of_le hδ (min_le_right _ _)
      have hc : h * (|x.2.1| + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hb
      have hq : |x.2.1| * h ^ 2 ≤ 1 := by nlinarith [abs_nonneg x.2.1]
      show x.1 * h ^ 2 * min 1 (|x.2.1| * h ^ 2) = 0 + 0 * h ^ 2 + x.1 * |x.2.1| * h ^ 4
      rw [min_eq_right hq]
      ring
    · rintro ⟨K, δ, hδ, hK⟩
      obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 4 * |K| + 4 := ⟨_, rfl⟩
      have hqpos : 0 < q := by rw [hq]; positivity
      have hpos : 0 < min (δ / 2) (1 / (q + 1)) := lt_min (by positivity) (by positivity)
      obtain ⟨h, hhd⟩ : ∃ h : ℝ, h = min (δ / 2) (1 / (q + 1)) := ⟨_, rfl⟩
      rw [← hhd] at hpos
      have hhδ : h < δ := by
        have := min_le_left (δ / 2) (1 / (q + 1))
        rw [← hhd] at this
        linarith
      have hle : h ≤ 1 / (q + 1) := by
        have := min_le_right (δ / 2) (1 / (q + 1))
        rw [← hhd] at this
        exact this
      have hc : h * (q + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hle
      have hq1 : q * h ^ 2 ≤ 1 := by nlinarith
      have hq2 : q * (h / 2) ^ 2 ≤ 1 := by nlinarith
      have H : |(4 / 3) * (1 * (h / 2) ^ 2 * min 1 (|q| * (h / 2) ^ 2))
          - (1 / 3) * (1 * h ^ 2 * min 1 (|q| * h ^ 2)) - 0| ≤ K * h ^ 4 * |(1:ℝ)| :=
        hK (1, q, 0) h hpos hhδ
      rw [abs_of_pos hqpos, min_eq_right hq1, min_eq_right hq2, abs_one] at H
      have H2 := (abs_le.mp H).1
      subst hq
      nlinarith [H2, pow_pos hpos 4, le_abs_self K]
