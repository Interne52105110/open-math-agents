import OMAStatements.S_mo_507073
import Mathlib

/-!
The normal core satisfies the universal property. Applying maximality in both directions gives uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_507073.main := by
  intro G _ H
  have h : H.normalCore.Normal ∧ H.normalCore ≤ H ∧
      ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore :=
    ⟨inferInstance, H.normalCore_le, fun _ _ hN => Subgroup.normal_le_normalCore.mpr hN⟩
  refine ⟨⟨H.normalCore, h, ?_⟩, h⟩
  intro L hL
  exact le_antisymm (h.2.2 L hL.1 hL.2.1) (hL.2.2 _ h.1 h.2.1)
