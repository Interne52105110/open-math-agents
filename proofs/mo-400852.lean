import OMAStatements.S_mo_400852
import Mathlib

/-!
Bound the sum of the coefficient norms on the compact set. Approximate all
factors to the same tolerance and use the triangle inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_400852.main := by
  classical
  intro n k M K p h hK hp hh e he
  let B := fun z : Fin n → ℂ => ∑ i, ‖MvPolynomial.eval z (p i)‖
  have hc : Continuous B := continuous_finsetSum _ fun i _ => (p i).continuous_eval.norm
  obtain ⟨b,hb⟩ := (hK.image hc).bddAbove
  have hpos : 0 < |b| + 1 := by positivity
  let d := e / (|b| + 1)
  have hd : 0 < d := div_pos he hpos
  choose g _ hg using fun i => hh i d hd
  refine ⟨∑ i, p i * g i, ?_, ?_⟩
  · intro z hz
    simp [map_sum, hp _ z hz]
  intro z hz
  have hB : B z < |b| + 1 :=
    lt_of_le_of_lt (hb (Set.mem_image_of_mem B hz)) (by linarith [le_abs_self b])
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ i, ‖MvPolynomial.eval z (p i)‖ * d := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_mul, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hg i z hz).le (norm_nonneg _)
    _ = B z * d := (Finset.sum_mul ..).symm
    _ < (|b| + 1) * d := mul_lt_mul_of_pos_right hB hd
    _ = e := mul_div_cancel₀ _ hpos.ne'
