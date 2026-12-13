import OMAStatements.S_mo_490637
import Mathlib

/-!
Clear the common nonnegative denominator and compute the two natural
numerators by recursion, using falling factorials for binomial coefficients.
-/

open OMA.S_mo_490637 in
theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  let c := fun n k : ℕ => n.descFactorial k / k.factorial
  let s := fun n m : ℕ => Nat.rec (motive := fun _ => ℕ) 0
    (fun j a => a + c (2 * (j+1) - 1) (j+1) * c (n - 2 * (j+1)) (j+1)) m
  have check : ∀ i : Fin 144, s (i.val+7) ((i.val+7)/3) ≤
      2 * s (i.val+6) ((i.val+7)/3) := by decide +kernel
  have hs (n m : ℕ) : (∑ k ∈ Finset.Icc 1 m, w k * (Nat.choose (n - 2*k) k : ℚ)) =
      (s n m : ℚ) := by
    induction m with
    | zero => simp [s]
    | succ m ih =>
      have he : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [he, Finset.sum_insert (by simp), ih]
      change _ = ((s n m + c (2 * (m+1) - 1) (m+1) * c (n - 2 * (m+1)) (m+1) : ℕ) : ℚ)
      simp only [w, Nat.choose_eq_descFactorial_div_factorial, c, Nat.cast_add, Nat.cast_mul]
      exact add_comm _ _
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have h := check ⟨n-7, by omega⟩
  dsimp only at h
  rw [show n - 7 + 7 = n by omega, show n - 7 + 6 = n - 1 by omega] at h
  unfold E
  rw [hs, hs, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast h
  · exact Finset.sum_nonneg fun k _ => by unfold w; positivity
