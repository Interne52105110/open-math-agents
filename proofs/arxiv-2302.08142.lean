import OMAStatements.S_arxiv_2302_08142
import Mathlib

/-!
The quotient by the kernel of a linear map is isomorphic to its range. Both evaluation maps are
surjective: the entries they read off are, up to sign, distinct free coordinates of the
ten-parameter family, so any prescribed values can be reached. Hence the quotients have the
dimensions of the targets, 3 and 3 + 3 = 6.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_08142.main := by
  intro K _
  have h0 : Function.Surjective (OMA.S_arxiv_2302_08142.pointEvaluation K 0) := by
    intro y
    refine ⟨⟨OMA.S_arxiv_2302_08142.quadricMatrix ![0, 0, y 0, 0, 0, -y 1, y 2, 0, 0, 0],
      ⟨![0, 0, y 0, 0, 0, -y 1, y 2, 0, 0, 0], rfl⟩⟩, ?_⟩
    funext i
    fin_cases i <;>
      simp [OMA.S_arxiv_2302_08142.pointEvaluation, OMA.S_arxiv_2302_08142.quadricMatrix]
  have h02 : Function.Surjective (OMA.S_arxiv_2302_08142.pairEvaluation K) := by
    intro y
    refine ⟨⟨OMA.S_arxiv_2302_08142.quadricMatrix
        ![0, -y.2 1, y.1 0, 0, -y.2 0, -y.1 1, y.1 2, 0, y.2 2, 0],
      ⟨![0, -y.2 1, y.1 0, 0, -y.2 0, -y.1 1, y.1 2, 0, y.2 2, 0], rfl⟩⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · funext i
      fin_cases i <;>
        simp [OMA.S_arxiv_2302_08142.pairEvaluation, OMA.S_arxiv_2302_08142.pointEvaluation,
          OMA.S_arxiv_2302_08142.quadricMatrix]
    · funext i
      fin_cases i <;>
        simp [OMA.S_arxiv_2302_08142.pairEvaluation, OMA.S_arxiv_2302_08142.pointEvaluation,
          OMA.S_arxiv_2302_08142.quadricMatrix]
  constructor
  · rw [(LinearMap.quotKerEquivRange _).finrank_eq, LinearMap.range_eq_top.mpr h0, finrank_top]
    simp
  · rw [(LinearMap.quotKerEquivRange _).finrank_eq, LinearMap.range_eq_top.mpr h02, finrank_top,
      Module.finrank_prod]
    simp
