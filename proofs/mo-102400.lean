import OMAStatements.S_mo_102400
import Mathlib

/-!
A bidirectional search from the two diagrams gives the sixteen moves below.
Check the resulting pairing on every ordered pair of vertices by reduction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_102400.main := by
  refine ⟨[(0, true), (0, true), (2, true), (1, false),
           (0, false), (3, false), (4, false), (3, true),
           (2, false), (5, false), (4, false), (3, true),
           (1, true), (2, false), (1, true), (0, true)], ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
