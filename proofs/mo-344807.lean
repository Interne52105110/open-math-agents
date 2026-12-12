import OMAStatements.S_mo_344807
import Mathlib

/-!
The fixed vectors are closed under addition and base scalars.
Equivariance carries each fixed vector to a fixed vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_344807.main := by
  constructor
  · intro k K V _ _ _ _ _ _ _ _ ha hs
    refine ⟨{ carrier := {v | ∀ σ : K ≃ₐ[k] K, σ • v = v}
              zero_mem' := ?_
              add_mem' := ?_
              smul_mem' := ?_ }, fun _ => Iff.rfl⟩
    · intro x y hx hy σ
      rw [ha, hx σ, hy σ]
    · intro σ
      simpa using hs σ 0 (0 : V)
    · intro a x hx σ
      rw [← IsScalarTower.algebraMap_smul K a x, hs, σ.commutes, hx σ]
  · intro k K V W _ _ _ _ _ _ _ _ _ f hf v hv σ
    rw [← hf, hv]
