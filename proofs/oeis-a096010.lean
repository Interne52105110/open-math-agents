import OMAStatements.S_oeis_a096010
import Mathlib

/-!
The statement is false. For n = 1, m = 0 we get A = 1, B = 3 and the Collatz map; the claim puts 3
in the set of new-cycle starts. But the orbit of 3 reaches 1 after 7 steps and then stays in
{1, 2, 4}, so any periodic point x on the orbit of 3 lies in {1, 2, 4}, and the smaller start 1
already reaches it.
-/

open OMA.S_oeis_a096010 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a096010.main) := by
  intro h
  have h1 : newCycle (step 1 3) 3 := (h 1 0 one_pos).1
  obtain ⟨_, x, k, p, hp, hpx, hk, hr⟩ := h1
  have hS : ∀ i : ℕ, (step 1 3)^[i] 1 = 1 ∨ (step 1 3)^[i] 1 = 2 ∨ (step 1 3)^[i] 1 = 4 := by
    intro i
    induction i with
    | zero => left; rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h] <;> decide
  have h73 : (step 1 3)^[7] 3 = 1 := by decide
  have e1 : (step 1 3)^[p * 7] x = x := Function.IsPeriodicPt.mul_const hpx 7
  have hx7 : x = (step 1 3)^[7 * (p - 1) + k] 1 := by
    calc x = (step 1 3)^[p * 7] x := e1.symm
      _ = (step 1 3)^[p * 7] ((step 1 3)^[k] 3) := by rw [hk]
      _ = (step 1 3)^[7 * (p - 1) + k + 7] 3 := by
        rw [← Function.iterate_add_apply, show p * 7 + k = 7 * (p - 1) + k + 7 by omega]
      _ = (step 1 3)^[7 * (p - 1) + k] 1 := by rw [Function.iterate_add_apply, h73]
  rcases hS (7 * (p - 1) + k) with h | h | h
  · have hx : x = 1 := hx7.trans h
    subst hx
    exact hr 1 one_pos (by norm_num) 0 rfl
  · have hx : x = 2 := hx7.trans h
    subst hx
    exact hr 1 one_pos (by norm_num) 2 (by decide)
  · have hx : x = 4 := hx7.trans h
    subst hx
    exact hr 1 one_pos (by norm_num) 1 (by decide)
