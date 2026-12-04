import OMAStatements.S_mo_327931
import Mathlib

/-!
Module categories satisfy Grothendieck's axiom AB5, so filtered colimits are exact there; this is
an instance of Mathlib. The module `ℚ` is not a zero object because its identity map is not the
zero map: it sends `1` to `1`.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_327931.main := by
  refine ⟨fun J _ _ => inferInstance, fun h => ?_⟩
  have e : (𝟙 (ModuleCat.of ℚ ℚ)) = 0 := h.eq_of_src _ _
  have e' := congrArg (fun f => f.hom (1 : ℚ)) e
  simp at e'
