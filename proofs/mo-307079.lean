import OMAStatements.S_mo_307079
import Mathlib

/-!
The statement is false. The correction and the conjugation are the same involution, so their
product is the identity and both values of `star g` fix every root. The roots `(0, 2)` and
`(0, 3)` both restrict to `2` but neither `star false` nor `star true` sends the first to the
second.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307079.main) := by
  intro h
  obtain ⟨g, hg⟩ := h 2 (by norm_num)
    ⟨⟨((0 : Fin 4), (2 : Fin 4)), by decide⟩, by decide⟩
    ⟨((0 : Fin 4), (2 : Fin 4)), by decide⟩ ⟨((0 : Fin 4), (3 : Fin 4)), by decide⟩
    (by decide) (by decide)
  revert g
  decide
