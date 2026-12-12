import OMAStatements.S_mo_261893
import Mathlib

/-!
Each power vanishes below its corresponding superdiagonal. This gives
nilpotence and the diagonal entries, and identifies the sum with the nilpotent exponential.
-/

open OMA.S_mo_261893 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_261893.main := by
  intro K _ _ n A B hA
  have hp (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, j ≤ i → M i j = 0)
      (k : ℕ) (i j : Fin n) (h : j.val < i.val + k) : (M ^ k) i j = 0 := by
    induction k generalizing i j with
    | zero =>
      have hij : i ≠ j := by omega
      simp [hij]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : j ≤ t
      · rw [hM _ _ ht, mul_zero]
      · rw [ih i t (by omega), zero_mul]
  have hn (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, j ≤ i → M i j = 0) :
      M ^ n = 0 := by
    ext i j
    exact hp M hM n i j (by omega)
  have he (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, j ≤ i → M i j = 0) :
      expN n M = IsNilpotent.exp M := by
    rw [expN, IsNilpotent.exp_eq_sum (hn M hM)]
    apply Finset.sum_congr rfl
    intro k _
    ext i j
    simp [Rat.smul_def]
  have ht (i j : Fin n) (h : j < i) : expN n A i j = 0 := by
    rw [expN, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.smul_apply, hp A hA k i j (by omega), smul_zero]
  have hd (i : Fin n) : expN n A i i = 1 := by
    rw [expN, Matrix.sum_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_of_lt i.isLt))]
    · simp
    · intro k _ hk
      rw [Matrix.smul_apply, hp A hA k i i (by omega), smul_zero]
  refine ⟨hn A hA, ht, hd, ?_, ?_⟩
  · have hu : (expN n A).IsUpperTriangular := fun {i j} => ht i j
    rw [Matrix.det_of_isUpperTriangular hu]
    simp [hd]
  · intro hB hab
    have hs (i j : Fin n) (h : j ≤ i) : (A + B) i j = 0 := by
      rw [Matrix.add_apply, hA _ _ h, hB _ _ h, add_zero]
    rw [he _ hs, he _ hA, he _ hB]
    exact IsNilpotent.exp_add_of_commute hab ⟨n, hn A hA⟩ ⟨n, hn B hB⟩
