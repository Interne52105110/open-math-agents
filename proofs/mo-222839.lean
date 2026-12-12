import OMAStatements.S_mo_222839
import Mathlib

/-!
Apply Nakayama to the whole module using the Jacobson radical of the local ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_222839.main := by
  intro R M _ _ _ _ _ x h
  exact top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge h.ge)
