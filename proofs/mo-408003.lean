import OMAStatements.S_mo_408003
import Mathlib

/-!
Part 1: `diag(1, 1, 1, -1)` is invertible, fixes the hyperplane `x 3 = 0`, and is not scalar
since `1 ≠ -1` when `2 ≠ 0`.
Part 2: the eight sign matrices `diag(±1, ±1, ±1, 1)` (signs read off the binary digits of
`k < 8`) preserve both diagonal quadrics, since every sign squares to `1`. Comparing the
`(3, 3)` entries forces the scalar to be `1`, and then the signs determine `k`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408003.main := by
  intro K _ h2
  have hne : (1 : K) ≠ -1 := by
    intro h
    apply h2
    linear_combination h
  refine ⟨?_, ?_⟩
  · refine ⟨Matrix.diagonal (fun t : Fin 4 => if t = 3 then (-1 : K) else 1), ?_, ?_, ?_⟩
    · rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro t
      split
      · exact isUnit_one.neg
      · exact isUnit_one
    · intro c hc
      have h0 := congrFun (congrFun hc 0) 0
      have h3 := congrFun (congrFun hc 3) 3
      rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        if_neg (show (0 : Fin 4) ≠ 3 by decide)] at h0
      rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        if_pos rfl] at h3
      exact hne (h0.trans h3.symm)
    · intro x hx
      funext t
      rw [Matrix.mulVec_diagonal]
      by_cases ht : t = 3
      · rw [if_pos ht, ht, hx, mul_zero]
      · rw [if_neg ht, one_mul]
  · intro a
    have hb3 : ∀ k : Fin 8, k.val.testBit (3 : Fin 4).val = false := by decide +kernel
    have hdec : ∀ i j : Fin 8,
        (∀ t : Fin 4, i.val.testBit t.val = j.val.testBit t.val) → i = j := by decide +kernel
    have hb : ∀ p q : Bool, ((if p then (-1 : K) else 1) = if q then (-1 : K) else 1) → p = q := by
      intro p q h
      cases p <;> cases q
      · rfl
      · rw [if_neg Bool.false_ne_true, if_pos rfl] at h
        exact (hne h).elim
      · rw [if_pos rfl, if_neg Bool.false_ne_true] at h
        exact (hne h.symm).elim
      · rfl
    have hsq : ∀ p : Bool, (if p then (-1 : K) else 1) ^ 2 = 1 := by
      intro p
      split <;> norm_num
    have hunit : ∀ p : Bool, IsUnit (if p then (-1 : K) else 1) := by
      intro p
      split
      · exact isUnit_one.neg
      · exact isUnit_one
    refine ⟨fun k => Matrix.diagonal
      (fun t : Fin 4 => if k.val.testBit t.val then (-1 : K) else 1), ?_, ?_, ?_⟩
    · intro k
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro t
      exact hunit _
    · rintro i j ⟨c, _, hij⟩
      have e : ∀ t : Fin 4, (if i.val.testBit t.val then (-1 : K) else 1) =
          c * (if j.val.testBit t.val then (-1 : K) else 1) := by
        intro t
        have := congrFun (congrFun hij t) t
        beta_reduce at this
        rwa [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          smul_eq_mul] at this
      have hc : c = 1 := by
        have h3 := e 3
        rw [hb3 i, hb3 j, if_neg Bool.false_ne_true, mul_one] at h3
        exact h3.symm
      subst hc
      apply hdec
      intro t
      apply hb
      have := e t
      rwa [one_mul] at this
    · intro k x
      constructor
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.mulVec_diagonal, mul_pow, hsq, one_mul]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.mulVec_diagonal, mul_pow, hsq, one_mul]
