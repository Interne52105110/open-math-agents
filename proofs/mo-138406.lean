import OMAStatements.S_mo_138406
import Mathlib

/-!
With indices in `Fin 2`, antisymmetry in each pair kills every entry with a repeated index in a
pair, and gives `A d 0 1 0 1 = A d 1 0 1 0`. Writing out the four cases of `(j, l)`, both sides
equal `2 * A d 1 0 1 0` when `j = l` and `0` otherwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_138406.main := by
  intro A h1 h2 d
  have a1 := h1 d 0 0 0 0
  have a2 := h1 d 1 1 1 1
  have a3 := h1 d 0 1 0 1
  have a4 := h2 d 1 0 0 1
  have a5 := h1 d 0 0 0 1
  have a6 := h2 d 1 0 1 1
  have a7 := h2 d 0 1 0 0
  have a8 := h1 d 1 1 1 0
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
    simp [Fin.sum_univ_two] <;> linarith
