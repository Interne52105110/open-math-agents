import OMAStatements.S_mo_345058
import Mathlib

/-!
Strict monotonicity follows by comparing absolute values on each
half-line. Equality of the ordered integrals forces equality almost
everywhere, and strictness then rules out any unequal component.
-/

open OMA.S_mo_345058 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_345058.main := by
  have mono (p : ℝ) (hp : 2 ≤ p) : StrictMono (flux p) := by
    have pos (x y : ℝ) (hx : 0 ≤ x) (h : x < y) : flux p x < flux p y := by
      have hy := hx.trans_lt h
      unfold flux
      rw [abs_of_nonneg hx, abs_of_pos hy]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx h.le (sub_nonneg.mpr hp)) hx)
        (mul_lt_mul_of_pos_left h (by positivity))
    intro x y h
    rcases le_or_gt 0 x with hx | hx
    · exact pos x y hx h
    rcases le_or_gt y 0 with hy | hy
    · simpa [flux] using pos (-y) (-x) (by linarith) (by linarith)
    · unfold flux
      exact lt_trans (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) _) hx)
        (by positivity)
  have strict (p a b : ℝ) (hp : 2 ≤ p) (h : a ≠ b) :
      0 < (flux p a - flux p b) * (a-b) := by
    rcases h.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (mono p hp h)) (sub_neg.mpr h)
    · exact mul_pos (sub_pos.mpr (mono p hp h)) (sub_pos.mpr h)
  have lt (p a b : ℝ) (hp : 2 ≤ p) (h : a ≠ b) :
      flux p b * (a-b) < flux p a * (a-b) := by
    simpa only [sub_mul, sub_pos] using strict p a b hp h
  have le (p a b : ℝ) (hp : 2 ≤ p) : flux p b * (a-b) ≤ flux p a * (a-b) := by
    by_cases h : a = b
    · rw [h]
    exact (lt p a b hp h).le
  refine ⟨strict, ?_⟩
  intro Ω _ μ n p q u v f U V hp hq hu hv eu ev
  have he := (integral_eq_iff_of_ae_le hv hu (Filter.Eventually.of_forall fun x =>
    add_le_add (Finset.sum_le_sum fun i _ => le _ (U i x) (V i x) (hp i))
      (le _ (u x) (v x) hq))).mp (ev.trans eu.symm)
  constructor
  · filter_upwards [he] with x hx
    by_contra h
    exact (ne_of_lt (add_lt_add_of_le_of_lt
      (Finset.sum_le_sum fun i _ => le _ (U i x) (V i x) (hp i))
      (lt _ _ _ hq h))) hx
  · intro i
    filter_upwards [he] with x hx
    by_contra h
    exact (ne_of_lt (add_lt_add_of_lt_of_le
      (Finset.sum_lt_sum (fun j _ => le _ (U j x) (V j x) (hp j))
        ⟨i, Finset.mem_univ _, lt _ _ _ (hp i) h⟩)
      (le _ (u x) (v x) hq))) hx
