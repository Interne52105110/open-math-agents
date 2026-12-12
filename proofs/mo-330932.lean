import OMAStatements.S_mo_330932
import Mathlib

/-!
Over either ring the coefficients satisfy the same recurrence. The truncated
geometric series realizes it and has a nonzero final coefficient.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_330932.main := by
  have solve (R : Type) [CommRing R] [IsDomain R] :
      (∀ (m : ℕ) (q : R[X]), X ^ (m + 1) ∣ (1 + X) * q - 1 →
        (∀ j ≤ m, q.coeff j = (-1 : R) ^ j) ∧ m ≤ q.natDegree) ∧
      (∀ m : ℕ, let q := ∑ j ∈ Finset.range (m + 1), C ((-1 : R) ^ j) * X ^ j; X ^ (m + 1) ∣ (1 + X) * q - 1 ∧ q.natDegree = m) := by
    constructor
    · intro m q h
      rw [X_pow_dvd_iff, add_mul, one_mul] at h
      have hc : ∀ j ≤ m, q.coeff j = (-1 : R) ^ j := by
        intro j hj
        induction j with
        | zero => simpa [sub_eq_zero] using h 0 (by omega)
        | succ j ih =>
          have e := h (j+1) (by omega)
          rw [coeff_sub, coeff_add, coeff_X_mul, coeff_one, if_neg (by omega),
            sub_zero, ih (by omega)] at e
          rw [pow_succ, mul_neg_one]
          exact eq_neg_of_add_eq_zero_left e
      exact ⟨hc, le_natDegree_of_ne_zero (by rw [hc m le_rfl]; exact pow_ne_zero _ (by simp))⟩
    · intro m
      let q := ∑ j ∈ Finset.range (m + 1), C ((-1 : R) ^ j) * X ^ j
      have hc (j : ℕ) : q.coeff j = if j < m + 1 then (-1 : R) ^ j else 0 := by
        simp only [q, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      change X ^ (m + 1) ∣ (1 + X) * q - 1 ∧ q.natDegree = m
      constructor
      · rw [X_pow_dvd_iff, add_mul, one_mul]
        intro j hj
        cases j with
        | zero => simp [hc]
        | succ j =>
          rw [coeff_sub, coeff_add, coeff_X_mul, coeff_one, if_neg (by omega),
            hc, hc, if_pos hj, if_pos (by omega), pow_succ]
          ring
      · refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero ?_)
        · intro j hj
          rw [hc, if_neg (by omega)]
        · rw [hc, if_pos (by omega)]
          exact pow_ne_zero _ (by simp)
  refine ⟨(solve ℤ).1, (solve ℤ).2, ?_⟩
  simpa [show (-1 : ZMod 2) = 1 by decide] using solve (ZMod 2)
