import OMAStatements.S_mo_238894
import Mathlib

/-!
The four entries are `transition p 0 0 = transition p 1 1 = 1 - p` and
`transition p 0 1 = transition p 1 0 = p`; every claim is then a two-term sum.
-/

open OMA.S_mo_238894 in
theorem OMA.solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  have h00 : transition p 0 0 = 1 - p := if_pos rfl
  have h11 : transition p 1 1 = 1 - p := if_pos rfl
  have h01 : transition p 0 1 = p := if_neg (by decide)
  have h10 : transition p 1 0 = p := if_neg (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold transition
    split_ifs <;> linarith
  · rw [Fin.forall_fin_two]
    constructor
    · rw [Fin.sum_univ_two, h00, h01]
      ring
    · rw [Fin.sum_univ_two, h10, h11]
      ring
  · rw [Fin.forall_fin_two]
    constructor
    · rw [Fin.sum_univ_two, h00, h10]
      ring
    · rw [Fin.sum_univ_two, h01, h11]
      ring
  · simp only [Fin.sum_univ_two, h00, h01, h10, h11]
    ring
