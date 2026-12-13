import OMAStatements.S_mo_213076
import Mathlib

/-!
Average the two binomial expansions to cancel the odd terms.
Reindex the remaining terms by doubling and expand the last factor.
-/

open Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n _
  let z : Polynomial ℂ := C Complex.I * X
  let f := fun i : ℕ => C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i)
  let g := fun j : ℕ => C (1 / 2 : ℂ) *
    (z ^ j * (k.choose j : Polynomial ℂ) + (-z) ^ j * (k.choose j : Polynomial ℂ))
  have he (i : ℕ) : f i = g (2 * i) := by
    have hz : z ^ (2 * i) = C ((-1 : ℂ) ^ i) * X ^ (2 * i) := by
      unfold z
      rw [mul_pow, ← map_pow, pow_mul Complex.I, Complex.I_sq]
    have hc : C (1 / 2 : ℂ) * 2 = (1 : Polynomial ℂ) := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    unfold f g
    rw [Even.neg_pow (show Even (2 * i) from ⟨i, two_mul i⟩), hz, map_mul, map_natCast,
      ← two_mul, ← mul_assoc, hc, one_mul]
    ring
  have hs : (∑ i ∈ range (k + 1), f i) =
      C (1 / 2 : ℂ) * ((1 + z) ^ k + (1 - z) ^ k) := by
    rw [sub_eq_add_neg, add_comm 1 z, add_comm 1 (-z), add_pow, add_pow]
    simp only [one_pow, mul_one, ← sum_add_distrib, mul_sum]
    change _ = ∑ j ∈ range (k + 1), g j
    refine sum_bij_ne_zero (fun i _ _ => 2 * i) ?_ ?_ ?_ (fun i _ _ => he i)
    · intro i _ hi
      rw [mem_range]
      by_contra! h
      exact hi (by simp [f, Nat.choose_eq_zero_of_lt (show k < 2 * i by omega)])
    · intro i _ _ j _ _ h
      omega
    · intro j hj h
      rw [mem_range] at hj
      rcases Nat.even_or_odd j with ⟨i, hi⟩ | ho
      · have e : 2 * i = j := by omega
        exact ⟨i, mem_range.mpr (by omega), by rw [he, e]; exact h, e⟩
      · exact (h (by simp [g, ho.neg_pow])).elim
  change _ = C (1 / 2 : ℂ) * ((1 + z) ^ k + (1 - z) ^ k) * (1 + X) ^ (n - k)
  rw [← hs, add_comm 1 X, add_pow, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold f
  rw [map_mul C _ (((n - k).choose r : ℕ) : ℂ), map_natCast, one_pow]
  ring
