import OMAStatements.S_arxiv_1809_06110
import Mathlib

/-!
Reading the nine entries of the matrix identity: `17 Q₀₀ = c`, `-8 Q₀ⱼ = 0` and `-8 Qᵢ₀ = 0` for
`i, j ≠ 0`, `2 Q₁₁ = 2 Q₂₂ = c` and `2 Q₁₂ = 2 Q₂₁ = 0`. With trace zero this forces `c = 0`, and
then every entry vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06110.main := by
  rintro Q _ hTrace ⟨c, hc⟩
  rw [Matrix.trace_fin_three] at hTrace
  have h00 := congrFun (congrFun hc 0) 0
  have h01 := congrFun (congrFun hc 0) 1
  have h02 := congrFun (congrFun hc 0) 2
  have h10 := congrFun (congrFun hc 1) 0
  have h11 := congrFun (congrFun hc 1) 1
  have h12 := congrFun (congrFun hc 1) 2
  have h20 := congrFun (congrFun hc 2) 0
  have h21 := congrFun (congrFun hc 2) 1
  have h22 := congrFun (congrFun hc 2) 2
  simp [OMA.S_arxiv_1809_06110.firstProjection] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  ext i j
  fin_cases i <;> fin_cases j
  · show Q 0 0 = 0
    linarith
  · show Q 0 1 = 0
    linarith
  · show Q 0 2 = 0
    linarith
  · show Q 1 0 = 0
    linarith
  · show Q 1 1 = 0
    linarith
  · show Q 1 2 = 0
    linarith
  · show Q 2 0 = 0
    linarith
  · show Q 2 1 = 0
    linarith
  · show Q 2 2 = 0
    linarith
