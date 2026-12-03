import OMAStatements.S_mo_411878
import Mathlib

/-!
Each step changes the parity of the sum of the two coordinates. So after `n` steps the coordinate
sum of a walk has the parity of its initial coordinate sum plus `n`. The two walks start with
coordinate sums of different parities, so they are never at the same point at the same time.
-/

theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA hB hsA hsB
  have key : ∀ P : ℕ → ℤ × ℤ, (∀ n, OMA.S_mo_411878.step (P n) (P (n + 1))) →
      ∀ n : ℕ, ((P n).1 + (P n).2 - (n : ℤ)) % 2 = ((P 0).1 + (P 0).2) % 2 := by
    intro P hP n
    induction n with
    | zero => simp
    | succ n ih =>
      have hc : ((P (n + 1)).1 + (P (n + 1)).2) % 2 = ((P n).1 + (P n).2 + 1) % 2 := by
        rcases hP n with h | h | h | h <;> rw [h] <;> dsimp only <;> omega
      push_cast
      omega
  intro n hn
  have h1 := key A hsA n
  have h2 := key B hsB n
  rw [hA, hn] at h1
  rw [hB] at h2
  dsimp only at h1 h2
  omega
