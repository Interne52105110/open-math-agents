import OMAStatements.S_mo_430184
import Mathlib

/-!
Contract the real factor to a point on each side and compose with the given homeomorphism.
-/

open ContinuousMap in
theorem OMA.solution : type_of% @OMA.S_mo_430184.main := by
  rintro M N _ _ ⟨e⟩
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit ℝ
  have collapse (X : Type) [TopologicalSpace X] : Nonempty (X × ℝ ≃ₕ X) :=
    ⟨((ContinuousMap.HomotopyEquiv.refl X).prodCongr h).trans (Homeomorph.prodUnique X Unit).toHomotopyEquiv⟩
  obtain ⟨a⟩ := collapse M
  obtain ⟨b⟩ := collapse N
  exact ⟨(a.symm.trans e.toHomotopyEquiv).trans b⟩
