import OMAStatements.S_mo_132523
import Mathlib

/-!
One-dimensional Poincare inequality on each row: with g x = 1 - 2x, the derivative of g u² integrates
to zero (u vanishes at both ends), and u² + (g u²)' ≤ v² + w² pointwise because
v² + w² + u² - 2 g u v = (v - g u)² + 4x(1-x) u² + w². Hence mass ≤ energy on every row,
every Rayleigh quotient is at least 1, and so is the infimum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132523.main := by
  intro T _ u v w hb hv _ hc hint
  have pt : ∀ i y, OMA.S_mo_132523.mass (u i) y ≤ OMA.S_mo_132523.energy (v i) (w i) y := by
    intro i y
    have hu : ∀ x, HasDerivAt (fun t => u i t y) (v i x y) x := fun x => hv i x y
    have ucont : Continuous (fun x => u i x y) :=
      continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
    have vc := (hc i y).1
    have wc := (hc i y).2
    have hD : ∀ x, HasDerivAt (fun t => (1 - 2 * t) * (u i t y * u i t y))
        (-(2 * 1) * (u i x y * u i x y) + (1 - 2 * x) * (v i x y * u i x y + u i x y * v i x y)) x :=
      fun x => (((hasDerivAt_id' x).const_mul 2).const_sub 1).mul ((hu x).mul (hu x))
    have g'cont : Continuous (fun x => -(2 * 1) * (u i x y * u i x y) +
        (1 - 2 * x) * (v i x y * u i x y + u i x y * v i x y)) := by fun_prop
    have hint0 : ∫ x in (0:ℝ)..1, (-(2 * 1) * (u i x y * u i x y) +
        (1 - 2 * x) * (v i x y * u i x y + u i x y * v i x y)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
        (g'cont.intervalIntegrable 0 1)]
      simp [(hb i y).1, (hb i y).2]
    have hi1 : IntervalIntegrable (fun x => (u i x y) ^ 2) MeasureTheory.volume 0 1 :=
      (ucont.pow 2).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun x => (v i x y) ^ 2 + (w i x y) ^ 2)
        MeasureTheory.volume 0 1 := ((vc.pow 2).add (wc.pow 2)).intervalIntegrable 0 1
    show ∫ x in (0:ℝ)..1, (u i x y) ^ 2 ≤ ∫ x in (0:ℝ)..1, (v i x y) ^ 2 + (w i x y) ^ 2
    calc ∫ x in (0:ℝ)..1, (u i x y) ^ 2
        = ∫ x in (0:ℝ)..1, ((u i x y) ^ 2 + (-(2 * 1) * (u i x y * u i x y) +
            (1 - 2 * x) * (v i x y * u i x y + u i x y * v i x y))) := by
          rw [intervalIntegral.integral_add hi1 (g'cont.intervalIntegrable 0 1), hint0, add_zero]
      _ ≤ ∫ x in (0:ℝ)..1, (v i x y) ^ 2 + (w i x y) ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hi1.add (g'cont.intervalIntegrable 0 1)) hi3 (fun x hx => ?_)
          nlinarith [sq_nonneg (v i x y - (1 - 2 * x) * u i x y), sq_nonneg (w i x y),
            mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) (sq_nonneg (u i x y))]
  have hR : ∀ i, 1 ≤ (∫ y in (0:ℝ)..1, OMA.S_mo_132523.energy (v i) (w i) y) /
      (∫ y in (0:ℝ)..1, OMA.S_mo_132523.mass (u i) y) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hint i
    rw [le_div_iff₀ h3, one_mul]
    exact intervalIntegral.integral_mono_on zero_le_one h1 h2 (fun y _ => pt i y)
  refine lt_of_lt_of_le one_pos (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨i, rfl⟩
  exact hR i
