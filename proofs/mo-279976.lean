import OMAStatements.S_mo_279976
import Mathlib

/-!
Part (1) is `IsometryEquiv.diam_univ`. For part (2), take r the minimum of the distances from x and y
to the endpoints of their intervals; balls in the reals are open intervals, translations are isometries
and map open intervals to translated open intervals. The diameters are given by `Real.diam_Ioo`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279976.main := by
  refine ⟨fun e => e.diam_univ, ?_⟩
  intro a b c d hab hcd
  refine ⟨?_, Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le, ?_⟩
  · rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
    refine ⟨min (min (x - a) (b - x)) (min (y - c) (d - y)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (sub_pos.2 hx1) (sub_pos.2 hx2)) (lt_min (sub_pos.2 hy1) (sub_pos.2 hy2))
    · rw [Real.ball_eq_Ioo]
      have h1 := min_le_left (min (x - a) (b - x)) (min (y - c) (d - y))
      have h2 := min_le_left (x - a) (b - x)
      have h3 := min_le_right (x - a) (b - x)
      exact Set.Ioo_subset_Ioo (by linarith) (by linarith)
    · rw [Real.ball_eq_Ioo]
      have h1 := min_le_right (min (x - a) (b - x)) (min (y - c) (d - y))
      have h2 := min_le_left (y - c) (d - y)
      have h3 := min_le_right (y - c) (d - y)
      exact Set.Ioo_subset_Ioo (by linarith) (by linarith)
    · exact Isometry.of_dist_eq fun z w => dist_add_right z w (y - x)
    · rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo, Set.image_add_const_Ioo]
      congr 1 <;> ring
  · intro h
    rw [Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le]
    exact h
