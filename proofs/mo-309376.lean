import OMAStatements.S_mo_309376
import Mathlib

/-! Take the constant self-dual two-form with coefficients `(1, 0, 0, 0, 0, 1)`. Its wedge with a
one-form `v` is `(v 2, v 3, v 0, v 1)`, so `v = (β 2, β 3, β 0, β 1)` works, and it is as smooth
as `β`. -/

theorem OMA.solution : type_of% @OMA.S_mo_309376.main := by
  intro β U hβ
  refine ⟨fun _ => ![1, 0, 0, 0, 0, 1], fun x => ![β x 2, β x 3, β x 0, β x 1],
    contDiffOn_const, ?_, ?_, ?_⟩
  · rw [contDiffOn_pi] at hβ ⊢
    intro i
    fin_cases i
    · exact hβ 2
    · exact hβ 3
    · exact hβ 0
    · exact hβ 1
  · intro x
    unfold OMA.S_mo_309376.hodge
    ext i
    fin_cases i <;> simp
  · intro x
    unfold OMA.S_mo_309376.wedge
    ext i
    fin_cases i <;> simp
