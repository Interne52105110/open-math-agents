import OMAStatements.S_mo_293590
import Mathlib

/-!
Intersect the closed equalizers of the translations and the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_293590.main := by
  intro G X _ _ _ _ _
  have h : IsClosed {x : X | ∀ g : G, g • x = x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  exact ⟨h, fun _ => h.isCompact⟩
