import OMAStatements.S_mo_394516
import Mathlib

/-!
Expand the minors for the polynomial identities.
Testing matrices with two standard columns isolates each coefficient.
-/

open OMA.S_mo_394516 in
theorem OMA.solution : type_of% @OMA.S_mo_394516.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ A U h i j
    unfold flagMinor2 minor2 matMul
    rw [h.1 0, h.1 1, h.2 1 0 (by decide), h.2 2 0 (by decide),
      h.2 3 0 (by decide), h.2 2 1 (by decide), h.2 3 1 (by decide)]
    ring
  · intro R _ A t i j
    simp +decide [flagMinor2, minor2, matMul, diagMat]
    ring
  · intro R _ A B i j
    unfold flagMinor2 minor2 matMul
    ring
  · intro R _ A
    unfold flagMinor2 minor2
    ring
  · intro R _ a b c d e f h
    let T := fun (i j : Fin 4) => (fun r s => if (r = i ∧ s = 0) ∨ (r = j ∧ s = 1)
      then (1 : R) else 0 : Mat4 R)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [T, flagMinor2, minor2] using h (T 0 1)
    · simpa [T, flagMinor2, minor2] using h (T 0 2)
    · simpa [T, flagMinor2, minor2] using h (T 0 3)
    · simpa [T, flagMinor2, minor2] using h (T 1 2)
    · simpa [T, flagMinor2, minor2] using h (T 1 3)
    · simpa [T, flagMinor2, minor2] using h (T 2 3)
