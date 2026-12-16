import OMAStatements.S_mo_316866
import Mathlib

/-!
At the maximal label the extra false vertex can be the last vertex.
Take the two labels in order and mark the second true.
-/

open OMA.S_mo_316866 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316866.main) := by
  intro h
  let x : Word 1 1 := ⟨![((0 : Fin 2), false), (1, true)], by
    intro i j
    fin_cases i <;> fin_cases j <;> decide⟩
  let y : Word 1 2 := ⟨![((0 : Fin 2), false), (1, true), (1, false)], by
    intro i j
    fin_cases i <;> fin_cases j <;> decide⟩
  have bad := h 1 (by decide) 1 1 x y 2 (Or.inr (by decide))
    (by unfold InStage; decide) (by unfold Nondegenerate; decide)
    (by unfold Nondegenerate; decide) (by unfold AppendedAt; decide)
  exact (lt_irrefl (Fin.last 2)) bad.2
