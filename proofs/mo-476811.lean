import OMAStatements.S_mo_476811
import Mathlib

/-!
Coefficients below n are prescribed by a finite sum of monomials, and divisibility by X^n
is vanishing of the coefficients below n (`Polynomial.X_pow_dvd_iff`). For the fibers, the
constant polynomial C (X - C s) maps to 0 at s and to the nonzero constant t - s at t.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_476811.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro R _
    refine ⟨?_, ?_⟩
    · intro a
      refine ⟨∑ i : Fin n, C (a i) * X ^ (i : ℕ), ?_⟩
      intro i
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · rw [coeff_C_mul_X_pow, if_pos rfl]
      · intro j _ hj
        rw [coeff_C_mul_X_pow, if_neg]
        intro h
        exact hj (Fin.ext h.symm)
      · intro h
        exact absurd (Finset.mem_univ i) h
    · intro f g
      rw [X_pow_dvd_iff]
      constructor
      · intro h i
        have := h i i.isLt
        rw [coeff_sub, sub_eq_zero] at this
        exact this
      · intro h d hd
        rw [coeff_sub, sub_eq_zero]
        exact h ⟨d, hd⟩
  · intro k _
    refine ⟨?_, dvd_rfl, ?_, ?_⟩
    · intro h
      rw [X_pow_dvd_iff] at h
      have := h 1 (by omega)
      rw [coeff_X_one] at this
      exact one_ne_zero this
    · intro t a b
      have hn0 : n ≠ 0 := by omega
      rw [sub_eq_zero, pow_eq_zero_iff hn0]
    · intro s t h
      have h0 : OMA.S_mo_476811.inFiber n s (C (X - C s)) := by
        unfold OMA.S_mo_476811.inFiber
        rw [X_pow_dvd_iff]
        intro d _
        rw [coeff_map, coe_evalRingHom, coeff_C]
        split_ifs
        · rw [eval_sub, eval_X, eval_C, sub_self]
        · exact eval_zero
      have h1 := (h _).mp h0
      unfold OMA.S_mo_476811.inFiber at h1
      rw [X_pow_dvd_iff] at h1
      have := h1 0 (by omega)
      rw [coeff_map, coe_evalRingHom, coeff_C_zero, eval_sub, eval_X, eval_C, sub_eq_zero] at this
      exact this.symm
