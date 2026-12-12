import OMAStatements.S_mo_119215
import Mathlib

/-!
Test the difference of two coordinate vectors. Multiplication by the parameter extends the equality of powers to zero, so polynomial extensionality and degree recover the exponents.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_119215.main := by
  intro k _ _ n a
  constructor
  · intro h i j
    have he : (X : k[X]) ^ (a i + 1) = X ^ (a j + 1) := by
      apply Polynomial.funext
      intro t
      by_cases ht : t = 0
      · simp [ht]
      have e := h t ht (fun _ => 1)
        (fun l => (if i = l then 1 else 0) - (if j = l then 1 else 0))
        (by simp [Finset.sum_sub_distrib])
      simp [mul_sub, Finset.sum_sub_distrib] at e
      rw [eval_pow, eval_pow, eval_X, pow_succ, pow_succ, sub_eq_zero.mp e]
    simpa using congrArg natDegree he
  · intro h t _ v ξ he
    by_cases hn : n = 0
    · subst n
      simp
    let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    calc
      _ = t ^ a j * ∑ i, v i * ξ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [h i j, mul_assoc]
      _ = 0 := by rw [he, mul_zero]
