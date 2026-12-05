import OMAStatements.S_arxiv_2412_02666
import Mathlib

/-!
Let d = y - x in (0,1). Any function equal to d on (0,1-d) and to 1-d on (1-d,1) has integral
2d(1-d) over [0,1]; this applies to the integrand of J. For I, substitute w = x - u and use
1-periodicity of w ↦ |fract w - fract (w + d)| to move the interval to [0,1], where the same
piecewise description holds. Finally 2d(1-d) ≤ 2d.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_02666.main := by
  have H : ∀ (d : ℝ) (h : ℝ → ℝ), 0 < d → d < 1 → (∀ u ∈ Set.Ioo 0 (1 - d), h u = d) →
      (∀ u ∈ Set.Ioo (1 - d) 1, h u = 1 - d) → ∫ u in (0:ℝ)..1, h u = 2 * d * (1 - d) := by
    intro d h hd0 hd1 h1 h2
    have i1 : IntervalIntegrable h MeasureTheory.volume 0 (1 - d) :=
      (intervalIntegrable_const (c := d)).congr_uIoo (by
        rw [Set.uIoo_of_le (by linarith)]
        intro u hu
        exact (h1 u hu).symm)
    have i2 : IntervalIntegrable h MeasureTheory.volume (1 - d) 1 :=
      (intervalIntegrable_const (c := 1 - d)).congr_uIoo (by
        rw [Set.uIoo_of_le (by linarith)]
        intro u hu
        exact (h2 u hu).symm)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => d) (by linarith) h1,
      intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 1 - d) (by linarith) h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring
  intro x y hxy hgap
  dsimp only
  have hd0 : 0 < y - x := by linarith
  have hJ : ∫ u in (0:ℝ)..1, |u - Int.fract (y - x + u)| = 2 * (y - x) * (1 - (y - x)) := by
    apply H (y - x) _ hd0 hgap
    · rintro u ⟨ha, hb⟩
      rw [(Int.fract_eq_self (a := y - x + u)).2 ⟨by linarith, by linarith⟩,
        show u - (y - x + u) = -(y - x) by ring, abs_neg, abs_of_pos hd0]
    · rintro u ⟨ha, hb⟩
      rw [(Int.fract_eq_iff (a := y - x + u) (b := y - x + u - 1)).2
          ⟨by linarith, by linarith, 1, by rw [Int.cast_one]; ring⟩,
        show u - (y - x + u - 1) = 1 - (y - x) by ring, abs_of_pos (by linarith)]
  have hg : Function.Periodic (fun w : ℝ => |Int.fract w - Int.fract (w + (y - x))|) 1 := by
    intro w
    show |Int.fract (w + 1) - Int.fract (w + 1 + (y - x))| = |Int.fract w - Int.fract (w + (y - x))|
    rw [Int.fract_add_one, show w + 1 + (y - x) = (w + (y - x)) + 1 by ring, Int.fract_add_one]
  have hI : ∫ u in (0:ℝ)..1, |Int.fract (x - u) - Int.fract (y - u)|
      = ∫ w in (0:ℝ)..1, |Int.fract w - Int.fract (w + (y - x))| := by
    have e2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (f := fun w : ℝ => |Int.fract w - Int.fract (w + (y - x))|) x
    have e3 := hg.intervalIntegral_add_eq (x - 1) 0
    rw [sub_add_cancel, zero_add] at e3
    rw [sub_zero] at e2
    refine Eq.trans ?_ (e2.trans e3)
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    show |Int.fract (x - u) - Int.fract (y - u)| = |Int.fract (x - u) - Int.fract (x - u + (y - x))|
    rw [show x - u + (y - x) = y - u by ring]
  have hI2 : ∫ w in (0:ℝ)..1, |Int.fract w - Int.fract (w + (y - x))|
      = 2 * (y - x) * (1 - (y - x)) := by
    apply H (y - x) _ hd0 hgap
    · rintro u ⟨ha, hb⟩
      rw [(Int.fract_eq_self (a := u)).2 ⟨ha.le, by linarith⟩,
        (Int.fract_eq_self (a := u + (y - x))).2 ⟨by linarith, by linarith⟩,
        show u - (u + (y - x)) = -(y - x) by ring, abs_neg, abs_of_pos hd0]
    · rintro u ⟨ha, hb⟩
      rw [(Int.fract_eq_self (a := u)).2 ⟨by linarith, hb⟩,
        (Int.fract_eq_iff (a := u + (y - x)) (b := u + (y - x) - 1)).2
          ⟨by linarith, by linarith, 1, by rw [Int.cast_one]; ring⟩,
        show u - (u + (y - x) - 1) = 1 - (y - x) by ring, abs_of_pos (by linarith)]
  refine ⟨?_, hJ, ?_⟩
  · rw [hI, hI2, hJ]
  · rw [hI, hI2]
    nlinarith [mul_pos hd0 hd0]
