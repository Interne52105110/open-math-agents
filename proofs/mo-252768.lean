import OMAStatements.S_mo_252768
import Mathlib

/-!
(1) Subtracting the circle equations gives x = d/2, then y is the nonnegative root.
(2) Near d < 2 the heights stay above a positive m, and the difference of heights times their
sum is (b - a)(b + a)/4, giving a Lipschitz constant 1/m.
(3) Near 2 the height of 2 - eta is about the square root of eta, which beats C * eta.
(4) Lipschitz constants multiply under composition.
-/

open OMA.S_mo_252768 in
theorem OMA.solution : type_of% @OMA.S_mo_252768.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd2 x y
    constructor
    · rintro ⟨h1, h2, hy⟩
      have hx : x = d / 2 := by
        have h3 : d * (d - 2 * x) = 0 := by linear_combination h2 - h1
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h hd.ne'
        · linarith
      refine ⟨hx, ?_⟩
      show y = Real.sqrt (1 - d ^ 2 / 4)
      rw [show 1 - d ^ 2 / 4 = y ^ 2 by linear_combination -h1 + (x + d / 2) * hx,
        Real.sqrt_sq hy]
    · rintro ⟨rfl, rfl⟩
      have h0 : 0 ≤ 1 - d ^ 2 / 4 := by nlinarith
      have hs : height d ^ 2 = 1 - d ^ 2 / 4 := Real.sq_sqrt h0
      refine ⟨by linear_combination hs, by linear_combination hs, Real.sqrt_nonneg _⟩
  · intro d hd hd2
    have he : 0 < 1 - ((2 + d) / 2) ^ 2 / 4 := by nlinarith
    have hm : 0 < Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4) := Real.sqrt_pos.mpr he
    refine ⟨(2 - d) / 2, 1 / Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4), by linarith, by positivity,
      ?_⟩
    intro a b ha ha2 hb hb2 hadr hbdr
    have ha' : a < (2 + d) / 2 := by
      have := (abs_lt.mp hadr).2
      linarith
    have hb' : b < (2 + d) / 2 := by
      have := (abs_lt.mp hbdr).2
      linarith
    have hma : Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4) ≤ height a :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hmb : Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4) ≤ height b :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hsa : height a ^ 2 = 1 - a ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
    have hsb : height b ^ 2 = 1 - b ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
    have hprod : (height a - height b) * (height a + height b) = (b - a) * (b + a) / 4 := by
      linear_combination hsa - hsb
    have hsum_pos : 0 < height a + height b := by linarith
    have hba : 0 < b + a := by linarith
    have h1 : |height a - height b| * (height a + height b) = |b - a| * (b + a) / 4 := by
      have := congrArg abs hprod
      rw [abs_mul, abs_of_pos hsum_pos, abs_div, abs_mul, abs_of_pos hba,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
      exact this
    rw [abs_sub_comm b a] at h1
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm]
    nlinarith [mul_nonneg (abs_nonneg (height a - height b))
      (by linarith : (0 : ℝ) ≤ height a + height b - 2 * Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4)),
      mul_nonneg (abs_nonneg (a - b)) (by linarith : (0 : ℝ) ≤ 4 - (b + a)),
      abs_nonneg (a - b)]
  · intro r C hr hC
    have h2 : height 2 = 0 := by
      show Real.sqrt (1 - 2 ^ 2 / 4) = 0
      norm_num
    obtain ⟨η, hη0, hηr, hηC⟩ : ∃ η : ℝ, 0 < η ∧ η < r ∧
        η * (4 * (C ^ 2 + 1)) ≤ 1 :=
      ⟨min (r / 2) (1 / (4 * (C ^ 2 + 1))),
        lt_min (by linarith) (by positivity),
        lt_of_le_of_lt (min_le_left _ _) (by linarith),
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)⟩
    refine ⟨2 - η, by nlinarith [mul_nonneg hη0.le (sq_nonneg C)], by linarith, ?_, ?_⟩
    · rw [show 2 - η - 2 = -η by ring, abs_neg, abs_of_pos hη0]
      exact hηr
    · have hnn : 0 ≤ height (2 - η) := Real.sqrt_nonneg _
      rw [h2, sub_zero, show 2 - η - 2 = -η by ring, abs_neg, abs_of_pos hη0,
        abs_of_nonneg hnn]
      show C * η < Real.sqrt (1 - (2 - η) ^ 2 / 4)
      rw [Real.lt_sqrt (mul_nonneg hC hη0.le)]
      nlinarith [mul_le_mul_of_nonneg_left hηC hη0.le, sq_nonneg C]
  · rintro f g A B ⟨-, hB⟩ hf hg x y
    calc |g (f x) - g (f y)| ≤ B * |f x - f y| := hg _ _
      _ ≤ B * (A * |x - y|) := mul_le_mul_of_nonneg_left (hf x y) hB
      _ = B * A * |x - y| := (mul_assoc _ _ _).symm
