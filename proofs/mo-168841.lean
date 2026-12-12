import OMAStatements.S_mo_168841
import Mathlib

/-!
Double complementation preserves meets and is monotone.
Distribute the meet before applying double complementation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_168841.main := by
  intro H _
  unfold OMA.S_mo_168841.regSup
  refine ⟨fun a b => ⟨compl_sup_distrib a b, compl_compl_inf_distrib a b,
    compl_compl_compl a⟩, by simp, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨by rw [compl_compl_inf_distrib, ha, hb], compl_compl_compl a,
      compl_compl_compl _, le_sup_left.trans le_compl_compl,
      le_sup_right.trans le_compl_compl, ?_, ?_, inf_compl_self a⟩
    · intro c hc hac hbc
      exact (compl_anti (compl_anti (sup_le hac hbc))).trans hc.le
    · rw [compl_sup_distrib, inf_compl_self, compl_bot]
  · intro a b c ha _ _
    rw [← inf_sup_left, compl_compl_inf_distrib, ha]
