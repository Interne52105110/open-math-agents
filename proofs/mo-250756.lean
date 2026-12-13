import OMAStatements.S_mo_250756
import Mathlib

/-!
Bound each summand by the relevant uniform bound. A coordinate vector
attains the maximum and a vector of signs attains the absolute sum.
-/

open OMA.S_mo_250756 in
theorem OMA.solution : type_of% @OMA.S_mo_250756.main := by
  intro n y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold lOneNorm
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => |y j|) hi) (abs_nonneg _)
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
      Finset.univ_nonempty (fun i => |y i|)
    refine ⟨fun i => if i = j then 1 else 0, ?_, ?_⟩
    · simp [lOneNorm, apply_ite abs]
    · simp [lInfNorm, hj, ite_mul]
  · intro x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hx i)
  · refine ⟨fun i => if 0 ≤ y i then 1 else -1, ?_, ?_⟩
    · intro i
      by_cases h : 0 ≤ y i <;> simp [h]
    · have he (i : Fin (n + 1)) : (if 0 ≤ y i then (1 : ℝ) else -1) * y i = |y i| := by
        split
        · rename_i h
          rw [one_mul, abs_of_nonneg h]
        · rename_i h
          rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      simp only [he]
      exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
