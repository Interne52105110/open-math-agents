import OMAStatements.S_mo_359195
import Mathlib

/-!
Recover the generators through abelianization and use the cardinal equality criterion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_359195.main := by
  intro X Y
  have h : Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Nonempty (X ≃ Y) :=
    ⟨Nonempty.map Equiv.ofFreeGroupEquiv, Nonempty.map FreeGroup.freeGroupCongr⟩
  exact ⟨h, h.trans Cardinal.eq.symm⟩
