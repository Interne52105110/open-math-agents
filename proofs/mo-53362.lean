import OMAStatements.S_mo_53362
import Mathlib

/-!
Existence of an isomorphism is `IsAlgClosure.equiv`. For `φ, ψ` take `g = φ⁻¹ ψ`
(i.e. `φ.symm.trans ψ`); both sides then evaluate to `ψ (σ (ψ⁻¹ x))`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_53362.main := by
  intro K L₁ L₂ _ _ _ _ _ _ _
  refine ⟨⟨IsAlgClosure.equiv K L₁ L₂⟩, fun φ ψ => ⟨φ.symm.trans ψ, fun σ => ?_⟩⟩
  ext x
  change (ψ.symm.trans (σ.trans ψ)) x =
    ((φ.symm.trans ψ) * (φ.symm.trans (σ.trans φ)) * (φ.symm.trans ψ)⁻¹) x
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  simp
