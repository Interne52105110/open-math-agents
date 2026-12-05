import OMAStatements.S_mo_511678
import Mathlib

/-!
This is the theorem of Cayley: the action of a group on itself by left multiplication is a
homomorphism into the permutations of the group, and it is injective because the action is
faithful.
-/

theorem OMA.solution : type_of% @OMA.S_mo_511678.main := by
  intro G _
  exact ⟨MulAction.toPermHom G G, MulAction.toPerm_injective⟩
