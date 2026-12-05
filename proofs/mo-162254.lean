import OMAStatements.S_mo_162254
import Mathlib

/-!
Finite computation: `jumpX = (1, -1)`, `jumpK₁ = (2, 0)`, `jumpK₂ = (1, 1)`,
`terminalV₁ = (2, 2)`, `terminalV₂ = (3, 1)`. All conditions are checked by evaluating
both outcomes; the last identity reduces to `jumpX i ^ 2 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  refine ⟨?_, fun i => ?_, ?_, ?_, fun i => ?_⟩
  · unfold OMA.S_mo_162254.jumpX
    norm_num [Fin.sum_univ_two]
  · unfold OMA.S_mo_162254.terminalV₁ OMA.S_mo_162254.terminalV₂ OMA.S_mo_162254.jumpK₁
      OMA.S_mo_162254.jumpK₂ OMA.S_mo_162254.jumpX
    fin_cases i <;> norm_num
  · unfold OMA.S_mo_162254.terminalV₁ OMA.S_mo_162254.jumpK₁ OMA.S_mo_162254.jumpX
    norm_num [Fin.sum_univ_two]
  · unfold OMA.S_mo_162254.terminalV₂ OMA.S_mo_162254.jumpK₂ OMA.S_mo_162254.jumpX
    norm_num [Fin.sum_univ_two]
  · unfold OMA.S_mo_162254.terminalV₁ OMA.S_mo_162254.terminalV₂ OMA.S_mo_162254.jumpK₁
      OMA.S_mo_162254.jumpK₂ OMA.S_mo_162254.jumpX
    fin_cases i <;> norm_num
