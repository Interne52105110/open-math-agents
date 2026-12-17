import OMAStatements.S_mo_168435
import Mathlib

/-!
The shear sends each transformed characteristic to a straight one.
Every nonnegative start time occurs by subtracting the spatial square.
-/

open OMA.S_mo_168435 in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_168435.main := by
  intro Ω m P _ F B _ _ _ y
  have eq (t x : ℝ) (ht : 0 ≤ t + x ^ 2) :
      (fun r : ℝ≥0 => shear y (flowTime t x r) (x + r)) =
      (fun r : ℝ≥0 => y ((t + x ^ 2).toNNReal + r) (x + r)) := by
    funext r
    unfold shear flowTime
    rw [show t + (r : ℝ) - 2 * x * r - (r : ℝ)^2 + (x + r)^2 =
      t + x^2 + r by ring, Real.toNNReal_add ht r.coe_nonneg, Real.toNNReal_coe]
  constructor
  · intro h t x ht
    rw [eq t x ht]
    exact h _ _
  · intro h s x
    have ht : 0 ≤ (s : ℝ) - x^2 + x^2 := by
      rw [sub_add_cancel]
      exact s.coe_nonneg
    have h' := h _ x ht
    rw [eq _ _ ht, sub_add_cancel, Real.toNNReal_coe] at h'
    exact h'
