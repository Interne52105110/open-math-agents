import OMAStatements.S_mo_356819
import Mathlib

/-!
By induction on `k` the power of the upper triangular matrix has entries `a ^ k` and `b ^ k` on
the diagonal, `0` below it, and an upper right entry `x` with `(a - b) x = c (a ^ k - b ^ k)`:
multiplying by the matrix once more replaces `x` by `a ^ k c + x b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356819.main := by
  intro p k a b c
  have e00 : OMA.S_mo_356819.upper p a b c 0 0 = a := rfl
  have e01 : OMA.S_mo_356819.upper p a b c 0 1 = c := rfl
  have e10 : OMA.S_mo_356819.upper p a b c 1 0 = 0 := rfl
  have e11 : OMA.S_mo_356819.upper p a b c 1 1 = b := rfl
  have key : ∀ k : ℕ, (OMA.S_mo_356819.upper p a b c ^ k) 0 0 = a ^ k ∧
      (OMA.S_mo_356819.upper p a b c ^ k) 1 0 = 0 ∧
      (OMA.S_mo_356819.upper p a b c ^ k) 1 1 = b ^ k ∧
      (a - b) * (OMA.S_mo_356819.upper p a b c ^ k) 0 1 = c * (a ^ k - b ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [pow_succ]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [e00, e01, e10, e11, h1, h2, h3]
      refine ⟨by ring, by ring, by ring, ?_⟩
      linear_combination b * h4
  exact ⟨(key k).1, (key k).2.2.2⟩
