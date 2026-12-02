import OMAStatements.S_arxiv_2605_22706
import Mathlib

/-!
Reading the first, second and fourth coordinates gives `2 a + 20 b + 11 c = -12`,
`-6 a - 69 b - 36 c = 30` and `-2 a - 35 b - 20 c = 6`. These force `b = 1`, `c = -1` and
`2 a = -21`, which has no integer solution.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_22706.main := by
  rintro ⟨a, b, c, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  simp at h0 h1 h3
  omega
