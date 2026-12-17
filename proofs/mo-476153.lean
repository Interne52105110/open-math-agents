import OMAStatements.S_mo_476153
import Mathlib

/-!
Use closure under addition and the two composition rules for compact operators.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476153.main := by
  intro E _ _
  exact ⟨isCompactOperator_zero, fun _ _ hf hg => hf.add hg,
    fun _ u hf => ⟨hf.comp_clm u, hf.clm_comp u⟩⟩
