import OMAStatements.S_mo_327396
import Mathlib

/-! Everything is one-dimensional: the counit condition forces `δ 1 = 1 ⊗ 1`, and then the last
condition at `v = w = 1` reads `1 ⊗ 1 = c • (1 ⊗ 1)`, that is `c = 1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_327396.main := by
  rintro c hc ⟨act, δ, h1, h2, h3⟩
  have hδ : δ 1 = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
    apply (TensorProduct.lid ℂ ℂ).injective
    rw [h2, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  have h4 := h3 1 1
  rw [hδ, TensorProduct.map_tmul, LinearMap.flip_apply, h1, LinearMap.id_apply] at h4
  have h5 := congrArg (TensorProduct.lid ℂ ℂ) h4
  simp only [map_smul, TensorProduct.lid_tmul, smul_eq_mul, mul_one] at h5
  exact hc h5.symm
