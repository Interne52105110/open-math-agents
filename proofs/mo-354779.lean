import OMAStatements.S_mo_354779
import Mathlib

/-!
For nonnegative `u, v` put `x = u - v`: each diagonal term of the sign-dependent form at `x` is
at most `aPlus u ^ 2 + aMinus v ^ 2`. Conversely, for a given `x` take `u` and `v` to be its
positive and negative parts, for which `u - v = x` and the two diagonal sums agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aPlus aMinus c ha
  constructor
  · intro hx u v hu hv
    refine le_trans (hx (u - v)) (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
    have hui := hu i
    have hvi := hv i
    have hp := (ha i).1
    have hm := (ha i).2
    rw [Pi.sub_apply]
    split_ifs with hs
    · nlinarith [mul_nonneg hp.le (mul_nonneg hvi (show 0 ≤ 2 * u i - v i by linarith)),
        mul_nonneg hm.le (sq_nonneg (v i))]
    · nlinarith [mul_nonneg hm.le (mul_nonneg hui (show 0 ≤ 2 * v i - u i by linarith)),
        mul_nonneg hp.le (sq_nonneg (u i))]
  · intro huv x
    have h1 := huv (fun i => max (x i) 0) (fun i => max (-(x i)) 0)
      (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    have e1 : ((fun i => max (x i) 0) - fun i => max (-(x i)) 0) = x := by
      funext i
      show max (x i) 0 - max (-(x i)) 0 = x i
      rcases le_total 0 (x i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (show -(x i) ≤ 0 by linarith)]
        exact sub_zero _
      · rw [max_eq_right hi, max_eq_left (show 0 ≤ -(x i) by linarith)]
        ring
    rw [e1] at h1
    refine le_trans h1 (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
    split_ifs with hs
    · rw [max_eq_left hs, max_eq_right (show -(x i) ≤ 0 by linarith)]
      exact le_of_eq (by ring)
    · have hs' : x i ≤ 0 := by linarith
      rw [max_eq_right hs', max_eq_left (show 0 ≤ -(x i) by linarith)]
      exact le_of_eq (by ring)
