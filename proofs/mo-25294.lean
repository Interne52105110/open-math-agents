import OMAStatements.S_mo_25294
import Mathlib

/-!
Positivity propagates through the finite backward sums. Normalize each
step by its backward mass and cancel the next mass by induction.
-/

open OMA.S_mo_25294 in
theorem OMA.solution : type_of% @OMA.S_mo_25294.main := by
  intro S _ _ site vol hv h _ U endpoint w g
  have hw (i j : S) : 0 < w i j := mul_pos (hv j) (Real.exp_pos _)
  have hb (n : ℕ) (x : S) : 0 < back w g n x := by
    induction n generalizing x with
    | zero => exact Real.exp_pos _
    | succ n ih =>
      rw [back]
      exact Finset.sum_pos (fun y _ => mul_pos (hw x y) (ih y)) Finset.univ_nonempty
  intro n x
  refine ⟨hb n x, fun y => div_pos (mul_pos (hw x y) (hb n y)) (hb (n+1) x), ?_, ?_, ?_⟩
  · unfold kernelB
    rw [← Finset.sum_div]
    exact div_self (hb (n+1) x).ne'
  · induction n generalizing x with
    | zero => simp [pathSum, back]
    | succ n ih => simp only [pathSum, back, ih]
  · induction n generalizing x with
    | zero =>
      intro f
      rw [draw, pathSum, eq_div_iff (hb 0 x).ne', back, mul_comm]
    | succ n ih =>
      intro f
      rw [draw, pathSum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [kernelB, ih]
      have h₁ := (hb n y).ne'
      have h₂ := (hb (n+1) x).ne'
      field_simp
