import OMAStatements.S_mo_389711
import Mathlib

/-!
The unit disc has area π > 1, so its image under an area preserving map would have measure π,
but the whole torus has measure 1.
-/

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_389711.main := by
  rintro p ⟨f, -, -, hf⟩
  have h1 := hf _ measurableSet_ball subset_rfl
  rw [EuclideanSpace.volume_ball_fin_two] at h1
  have h2 : volume (f '' ball 0 1) ≤ 1 := by
    calc volume (f '' ball 0 1) ≤ volume (Set.univ : Set OMA.S_mo_389711.Torus) :=
          measure_mono (Set.subset_univ _)
      _ = 1 := by
        rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
          AddCircle.measure_univ]
        simp
  rw [h1, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_le_one] at h2
  linarith [Real.pi_gt_three]
