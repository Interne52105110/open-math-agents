import OMAStatements.S_mo_433666
import Mathlib

/-!
Over the opposite of the real field every module has a basis, and the regular
module is simple. The required numbering would make the reals countable.
-/

open OMA.S_mo_433666 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433666.main) := by
  intro h
  have hf : FiniteRepresentationType ℝᵐᵒᵖ := by
    refine ⟨1, fun _ => ModuleCat.of ℝᵐᵒᵖ ℝᵐᵒᵖ, ?_, ?_⟩
    · intro k
      change IndecomposableModule ℝᵐᵒᵖ (ModuleCat.of ℝᵐᵒᵖ ℝᵐᵒᵖ)
      refine ⟨inferInstance, ?_⟩
      intro U V huv
      change Submodule ℝᵐᵒᵖ ℝᵐᵒᵖ at U V
      rcases eq_bot_or_eq_top U with hu | hu
      · exact Or.inl hu
      · right
        have hd := huv.inf_eq_bot
        rw [hu, top_inf_eq] at hd
        exact hd
    · intro M
      let b := Module.Free.chooseBasis ℝᵐᵒᵖ M
      refine ⟨Module.Free.ChooseBasisIndex ℝᵐᵒᵖ M, fun _ => 0, ?_⟩
      classical
      exact ⟨b.repr.trans (finsuppLequivDFinsupp ℝᵐᵒᵖ)⟩
  obtain ⟨e, _⟩ := h ℝ hf
  exact not_countable (α := ℝ) (Function.Injective.countable
    (e.injective.comp MulOpposite.op_injective))
