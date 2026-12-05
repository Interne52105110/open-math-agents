import OMAStatements.S_mo_181931
import Mathlib

/-!
Take v' = v + line target - line (det v). Its rank is rank v + 1 - 1 = rank v, and its
determinant is det v + target - det v = target, whose degree is that of det v by hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  refine ⟨v + line target - line (det v), ?_, ?_, ?_⟩
  · rw [map_sub, map_add, hr, hr]
    ring
  · rw [map_sub, map_add, hd, hd]
    abel
  · rw [map_sub, map_add, hd, hd, add_sub_cancel_left]
    exact hdeg
