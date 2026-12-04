import OMAStatements.S_mo_393774
import Mathlib

/-!
The statement is false as formalised (sign error). Take a = 0, x = 1, b = 2, c = 1, p = 1/2,
q = -1/2, G y = min (y/2) (1 - y/2) and u the constant 1. All hypotheses hold, but the
integrand of the right side is the constant -1/2, so the integral is at most 0, while u x = 1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393774.main) := by
  intro h
  have hGc : ContinuousOn (fun y : ℝ => min (y / 2) (1 - y / 2)) (Set.Icc 0 2) :=
    (Continuous.min (continuous_id.div_const 2)
      (continuous_const.sub (continuous_id.div_const 2))).continuousOn
  have hleft : ∀ y ∈ Set.Icc (0:ℝ) 1,
      HasDerivWithinAt (fun y : ℝ => min (y / 2) (1 - y / 2)) ((1/2) / 1) (Set.Icc 0 1) y := by
    intro y hy
    have h1 := ((hasDerivAt_id y).div_const 2).hasDerivWithinAt (s := Set.Icc 0 1)
    refine (h1.congr (fun z hz => ?_) ?_).congr_deriv (by norm_num)
    · show min (z / 2) (1 - z / 2) = id z / 2
      rw [min_eq_left (by linarith [hz.2])]
      rfl
    · show min (y / 2) (1 - y / 2) = id y / 2
      rw [min_eq_left (by linarith [hy.2])]
      rfl
  have hright : ∀ y ∈ Set.Icc (1:ℝ) 2,
      HasDerivWithinAt (fun y : ℝ => min (y / 2) (1 - y / 2)) ((-1/2) / 1) (Set.Icc 1 2) y := by
    intro y hy
    have h1 := (((hasDerivAt_id y).div_const 2).const_sub 1).hasDerivWithinAt (s := Set.Icc 1 2)
    refine (h1.congr (fun z hz => ?_) ?_).congr_deriv (by norm_num)
    · show min (z / 2) (1 - z / 2) = 1 - id z / 2
      rw [min_eq_right (by linarith [hz.1])]
      rfl
    · show min (y / 2) (1 - y / 2) = 1 - id y / 2
      rw [min_eq_right (by linarith [hy.1])]
      rfl
  have key := h 0 2 1 1 (by norm_num) (by norm_num) one_pos
    (fun y : ℝ => min (y / 2) (1 - y / 2)) (1/2) (-1/2) hGc (by norm_num) (by norm_num)
    hleft hright (by norm_num) (fun _ => 1) 0
    (fun y _ => (hasDerivWithinAt_const _ _ _).congr_deriv (by norm_num))
  have hle : ∫ y in frontier (Set.Ioo (0:ℝ) 2),
      (1:ℝ) * (if y = 0 then -(1/2:ℝ) else -1/2) ∂MeasureTheory.Measure.count ≤ 0 :=
    MeasureTheory.integral_nonpos (fun y => by split_ifs <;> norm_num)
  linarith
