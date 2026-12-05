import OMAStatements.S_arxiv_2605_07538
import Mathlib

/-!
Write v = (k, η - k t, l) and w = (k', η' - k' t, l'), so that a = |v|, b = |w| and
d = |v - w|. The first two estimates are the triangle inequality (via Cauchy-Schwarz).
The rate equals -2 p1 p2 with p = v / |v|, and each coordinate satisfies
|p_i - q_i| * |w| ≤ 2 d, which gives |rate v - rate w| * |w| ≤ 8 d with |w| ≥ |k'|.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_07538.main := by
  intro t k k' η η' l l' hpos hk'
  dsimp only
  have key : ∀ x1 x2 x3 y1 y2 y3 : ℝ, 0 < x1 ^ 2 + x2 ^ 2 + x3 ^ 2 → 0 < |y1| →
      |(Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2))⁻¹ - (Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2))⁻¹| ≤
        Real.sqrt ((x1 - y1) ^ 2 + (x2 - y2) ^ 2 + (x3 - y3) ^ 2) *
          (Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2))⁻¹ * (Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2))⁻¹ ∧
      |Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) - Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)| ≤
        Real.sqrt ((x1 - y1) ^ 2 + (x2 - y2) ^ 2 + (x3 - y3) ^ 2) ∧
      |-2 * x1 * x2 / (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) - -2 * y1 * y2 / (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)| ≤
        8 * Real.sqrt ((x1 - y1) ^ 2 + (x2 - y2) ^ 2 + (x3 - y3) ^ 2) * |y1|⁻¹ := by
    intro x1 x2 x3 y1 y2 y3 hSA hy
    have hA2 : Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ^ 2 = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 :=
      Real.sq_sqrt hSA.le
    have hApos : 0 < Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := Real.sqrt_pos.mpr hSA
    have hB2 : Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 2 = y1 ^ 2 + y2 ^ 2 + y3 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hBy : |y1| ≤ Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg y2, sq_nonneg y3])
    have hBy2 : |y2| ≤ Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg y1, sq_nonneg y3])
    have hx1 : |x1| ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg x2, sq_nonneg x3])
    have hx2 : |x2| ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg x1, sq_nonneg x3])
    have hd1 : |x1 - y1| ≤ Real.sqrt ((x1 - y1) ^ 2 + (x2 - y2) ^ 2 + (x3 - y3) ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (x2 - y2), sq_nonneg (x3 - y3)])
    have hd2 : |x2 - y2| ≤ Real.sqrt ((x1 - y1) ^ 2 + (x2 - y2) ^ 2 + (x3 - y3) ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (x1 - y1), sq_nonneg (x3 - y3)])
    have hBpos : 0 < Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := lt_of_lt_of_le hy hBy
    set A := Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2)
    set B := Real.sqrt (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)
    set D := Real.sqrt ((x1 - y1) ^ 2 + (x2 - y2) ^ 2 + (x3 - y3) ^ 2)
    have hlag : (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤ (A * B) ^ 2 := by
      rw [mul_pow, hA2, hB2]
      nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1),
        sq_nonneg (x2 * y3 - x3 * y2)]
    have hcs : x1 * y1 + x2 * y2 + x3 * y3 ≤ A * B := by
      nlinarith [mul_pos hApos hBpos]
    have hAB : |A - B| ≤ D := Real.abs_le_sqrt (by nlinarith)
    have hAA : A * A⁻¹ = 1 := mul_inv_cancel₀ hApos.ne'
    have hBB : B * B⁻¹ = 1 := mul_inv_cancel₀ hBpos.ne'
    refine ⟨?_, hAB, ?_⟩
    · have e : A⁻¹ - B⁻¹ = (B - A) * (A⁻¹ * B⁻¹) := by
        linear_combination (-A⁻¹) * hBB + B⁻¹ * hAA
      rw [e, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hApos) (inv_pos.mpr hBpos)), mul_assoc D]
      exact mul_le_mul_of_nonneg_right (by rwa [abs_sub_comm]) (by positivity)
    · have hp : ∀ x y : ℝ, |x| ≤ A → |x - y| ≤ D → |x / A - y / B| * B ≤ 2 * D := by
        intro x y hx hxy
        have e : (x / A - y / B) * B = (x - y) + x / A * (B - A) := by
          linear_combination (-y) * hBB + x * hAA
        have h1 : |x / A| ≤ 1 := by
          rw [abs_div, abs_of_pos hApos]
          exact (div_le_one hApos).mpr hx
        have h2 : |x / A| * |B - A| ≤ D := by
          rw [abs_sub_comm]
          exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hAB
        have h4 : |x / A - y / B| * B = |(x / A - y / B) * B| := by
          rw [abs_mul, abs_of_pos hBpos]
        rw [h4, e]
        have h3 := abs_add_le (x - y) (x / A * (B - A))
        rw [abs_mul] at h3
        linarith
      have e1 : -2 * x1 * x2 / (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) = -2 * (x1 / A) * (x2 / A) := by
        rw [← hA2]
        ring
      have e2 : -2 * y1 * y2 / (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) = -2 * (y1 / B) * (y2 / B) := by
        rw [← hB2]
        ring
      have q1 := hp x1 y1 hx1 hd1
      have q2 := hp x2 y2 hx2 hd2
      have hp1 : |x1 / A| ≤ 1 := by
        rw [abs_div, abs_of_pos hApos]
        exact (div_le_one hApos).mpr hx1
      have hq2 : |y2 / B| ≤ 1 := by
        rw [abs_div, abs_of_pos hBpos]
        exact (div_le_one hBpos).mpr hBy2
      have e3 : -2 * (x1 / A) * (x2 / A) - -2 * (y1 / B) * (y2 / B) =
          -2 * (x1 / A * (x2 / A - y2 / B) + y2 / B * (x1 / A - y1 / B)) := by ring
      have hb : |-2 * (x1 / A) * (x2 / A) - -2 * (y1 / B) * (y2 / B)| ≤
          2 * (|x2 / A - y2 / B| + |x1 / A - y1 / B|) := by
        rw [e3, abs_mul]
        have h5 := abs_add_le (x1 / A * (x2 / A - y2 / B)) (y2 / B * (x1 / A - y1 / B))
        rw [abs_mul, abs_mul] at h5
        have h6 := mul_le_of_le_one_left (abs_nonneg (x2 / A - y2 / B)) hp1
        have h7 := mul_le_of_le_one_left (abs_nonneg (x1 / A - y1 / B)) hq2
        norm_num
        linarith
      rw [e1, e2, ← div_eq_mul_inv, le_div_iff₀ hy]
      nlinarith [mul_le_mul_of_nonneg_left hBy
          (abs_nonneg (-2 * (x1 / A) * (x2 / A) - -2 * (y1 / B) * (y2 / B))),
        mul_le_mul_of_nonneg_right hb hBpos.le]
  have hy1 : (0 : ℝ) < |(k' : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk')
  have hrate : ∀ (k : ℤ) (η : ℝ) (l : ℤ), OMA.S_arxiv_2605_07538.rate t k η l =
      -2 * (k : ℝ) * (η - k * t) / OMA.S_arxiv_2605_07538.symbol t k η l := by
    intro k η l
    unfold OMA.S_arxiv_2605_07538.rate
    congr 1
    have hf : (fun u => OMA.S_arxiv_2605_07538.symbol u k η l) =
        fun u => (k : ℝ) ^ 2 + (η - k * u) * (η - k * u) + (l : ℝ) ^ 2 := by
      funext u
      unfold OMA.S_arxiv_2605_07538.symbol
      ring
    have h : HasDerivAt (fun u => (k : ℝ) ^ 2 + (η - k * u) * (η - k * u) + (l : ℝ) ^ 2)
        (-2 * (k : ℝ) * (η - k * t)) t := by
      have g := ((hasDerivAt_id' t).const_mul (k : ℝ)).const_sub η
      exact (((g.mul g).const_add ((k : ℝ) ^ 2)).add_const ((l : ℝ) ^ 2)).congr_deriv (by ring)
    rw [hf]
    exact h.deriv
  have hS : ∀ (k : ℤ) (η : ℝ) (l : ℤ), OMA.S_arxiv_2605_07538.symbol t k η l =
      (k : ℝ) ^ 2 + (η - k * t) ^ 2 + (l : ℝ) ^ 2 := fun _ _ _ => rfl
  have hSd : OMA.S_arxiv_2605_07538.symbol t (k - k') (η - η') (l - l') =
      ((k : ℝ) - k') ^ 2 + ((η - k * t) - (η' - k' * t)) ^ 2 + ((l : ℝ) - l') ^ 2 := by
    rw [hS]
    push_cast
    ring
  rw [hrate, hrate, hSd, hS, hS]
  rw [hS] at hpos
  exact key (k : ℝ) (η - k * t) l k' (η' - k' * t) l' hpos hy1
