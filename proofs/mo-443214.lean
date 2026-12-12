import OMAStatements.S_mo_443214
import Mathlib

/-!
The value of minus one squares to one. Recover the larger summand by subtracting the smaller one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_443214.main := by
  intro A _ v _ h1 hm ha
  have hn : v (-1) = 1 := by
    have h : v (-1) ^ 2 = 1 := by rw [sq, ← hm, neg_mul_neg, one_mul, h1]
    exact (sq_eq_sq₀ (show 0 ≤ v (-1) from bot_le) zero_le_one).mp (by rw [h, one_pow])
  have neg : ∀ a, v (-a) = v a := by
    intro a
    simpa only [neg_one_mul, hn, one_mul] using hm (-1) a
  have big : ∀ a b, v b < v a → v (a + b) = v a := by
    intro a b hab
    refine le_antisymm ((ha a b).trans (max_le le_rfl hab.le)) ?_
    have h := ha (a + b) (-b)
    rw [add_neg_cancel_right, neg] at h
    exact (le_max_iff.mp h).resolve_right hab.not_ge
  refine ⟨fun a b => (ha a b).trans (max_le (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_left bot_le)), neg, ?_⟩
  intro a b h
  rcases lt_or_gt_of_ne h with hab | hab
  · rw [add_comm, big b a hab, max_eq_right hab.le]
  · rw [big a b hab, max_eq_left hab.le]
