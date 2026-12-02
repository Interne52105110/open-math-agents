import OMAStatements.S_mo_267862
import Mathlib

/-!
Take `w` the 3-cycle sending 0, 1, 2 to 1, 2, 0, let `X` be the elementary matrix with an extra 1
in position (1, 2), and `Y = Z` the elementary matrix with an extra 1 in position (0, 1), which is
its own inverse over the field with two elements. Then `Y * X * Z` has a 1 in position (0, 2),
which the permuted condition forbids. Everything is a finite check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, !![1, 0, 0; 0, 1, 1; 0, 0, 1],
    !![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 1, 0; 0, 1, 0; 0, 0, 1], ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_267862.InBoth OMA.S_mo_267862.Upper
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro i
      fin_cases i <;> decide +kernel
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
  · unfold OMA.S_mo_267862.Upper
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> decide +kernel
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · unfold OMA.S_mo_267862.InBoth OMA.S_mo_267862.Upper
    intro h
    exact absurd (h.2.2 2 1 (by decide)) (by decide +kernel)
