import OMAStatements.S_mo_369438
import Mathlib

/-!
The statement fails for `M = N = ℤ` and `d = id`: then `d.lTensor ℤ` is the identity of `ℤ ⊗ ℤ`, its
range is everything, and the quotient is zero. A linear equivalence with `ℤ ⊗ ℤ` would make every
element of `ℤ ⊗ ℤ` zero, but `ℤ ⊗ ℤ ≃ ℤ` is not trivial.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369438.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ ℤ LinearMap.id
  have key : ∀ t, e.symm t = 0 := by
    intro t
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e.symm t)
    rw [← hy, Submodule.Quotient.mk_eq_zero, LinearMap.lTensor_id, LinearMap.range_id]
    exact Submodule.mem_top
  have h0 : ∀ t : TensorProduct ℤ ℤ ℤ, t = 0 := by
    intro t
    have h1 := congrArg e (key t)
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    exact h1
  have h4 := h0 ((TensorProduct.lid ℤ ℤ).symm 1)
  have h5 : (1 : ℤ) = 0 :=
    ((TensorProduct.lid ℤ ℤ).apply_symm_apply 1).symm.trans
      ((congrArg (TensorProduct.lid ℤ ℤ) h4).trans (map_zero _))
  exact one_ne_zero h5
