import OMAStatements.S_mo_392102
import Mathlib

/-!
The evaluation map sends `1 ⊗ b j` to the `j`-th column of the embedding matrix `A`, so
its range is exactly `{A *ᵥ z}`. Part 1 follows by expanding `s` in the basis `b`.
Part 2 uses `adjugate A * A = A * adjugate A = det A • 1` and the injectivity of
multiplication by `det A`.
-/

open scoped TensorProduct Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ A
  have hA : ∀ i j, A i j = σ i (b j) := fun _ _ => rfl
  have E : ∀ j, OMA.S_mo_392102.evaluateAll b σ ((1 : R) ⊗ₜ[ℤ] b j) = fun i => σ i (b j) := by
    intro j
    unfold OMA.S_mo_392102.evaluateAll
    rw [← Module.Basis.baseChange_apply, Module.Basis.constr_basis]
  have T : ∀ (r : R) j, r ⊗ₜ[ℤ] b j = r • ((1 : R) ⊗ₜ[ℤ] b j) := by
    intro r j
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine ⟨?_, ?_⟩
  · intro r s i
    conv_lhs => rw [← b.sum_repr s]
    rw [TensorProduct.tmul_sum, map_sum, Finset.sum_apply]
    conv_rhs => rw [← b.sum_repr s]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, map_zsmul, T, map_smul, E, map_zsmul]
    simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
    ring
  · intro hinj y
    have key : ∀ z : Fin d → R,
        OMA.S_mo_392102.evaluateAll b σ (∑ j, z j • ((1 : R) ⊗ₜ[ℤ] b j)) = A *ᵥ z := by
      intro z
      ext i
      rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, E, Pi.smul_apply, smul_eq_mul, hA, mul_comm]
    have rng : y ∈ Set.range (OMA.S_mo_392102.evaluateAll b σ) ↔ ∃ z, A *ᵥ z = y := by
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨fun j => (b.baseChange R).repr t j, ?_⟩
        rw [← key]
        conv_rhs => rw [← (b.baseChange R).sum_repr t]
        simp only [Module.Basis.baseChange_apply]
      · rintro ⟨z, rfl⟩
        exact ⟨_, key z⟩
    rw [rng]
    constructor
    · rintro ⟨z, rfl⟩ i
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
      exact Dvd.intro _ rfl
    · intro h
      choose z hz using h
      refine ⟨z, ?_⟩
      have h1 : A.adjugate *ᵥ y = A.det • z := by
        ext i
        rw [hz i, Pi.smul_apply, smul_eq_mul]
      have h2 : A *ᵥ (A.adjugate *ᵥ y) = A.det • y := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [h1, Matrix.mulVec_smul] at h2
      ext i
      apply hinj
      have := congrFun h2 i
      simpa only [Pi.smul_apply, smul_eq_mul] using this
