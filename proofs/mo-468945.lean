import OMAStatements.S_mo_468945
import Mathlib

/-!
Move both output frequency sums inside the input sums. Each input
pair contributes at just its frequency sum, which lies in the doubled interval.
For the zero slice solve the two frequency equations explicitly.
-/

open OMA.S_mo_468945 in
theorem OMA.solution : type_of% @OMA.S_mo_468945.main := by
  intro a b n
  have add {x y : ℤ} (hx : x ∈ symIcc n) (hy : y ∈ symIcc n) :
      x+y ∈ symIcc (2*n) := by
    simp [symIcc] at hx hy ⊢
    omega
  have swap (f : ℤ → ℤ → ℂ) :
      (∑ i ∈ symIcc (2*n), ∑ j ∈ symIcc n, f i j) =
      ∑ j ∈ symIcc n, ∑ i ∈ symIcc (2*n), f i j := Finset.sum_comm
  constructor
  · intro t u v
    unfold polyA polyB coeffC
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, swap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun l hl => ?_
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_eq_single_of_mem (j+p) (add hj hp)]
    · rw [Finset.sum_eq_single_of_mem (l+q) (add hl hq)]
      · rw [if_pos ⟨rfl, rfl⟩]
        simp only [Int.cast_add, mul_add, add_mul, Complex.exp_add]
        ring
      · intro L _ h
        simp [Ne.symm h]
    · intro J _ h
      simp [Ne.symm h]
  · intro J k
    unfold coeffC
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hn : -l ∈ symIcc n := by
      simp [symIcc] at hl ⊢
      omega
    have eq (p q : ℤ) : (j+p = J ∧ l+q = 0) ↔ (p = J-j ∧ q = -l) := by omega
    simp only [eq, ite_and]
    by_cases h : J-j ∈ symIcc n
    · rw [if_pos h, Finset.sum_eq_single_of_mem (J-j) h]
      · simp [hn]
      · intro p _ hp
        simp [hp]
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun p hp => by
        have ne : p ≠ J-j := fun e => h (e ▸ hp)
        simp [ne]
