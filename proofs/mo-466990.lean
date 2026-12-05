import OMAStatements.S_mo_466990
import Mathlib

/-!
The map `test` is linear (pointwise linearity of the inner product) and bounded by `B` (Cauchy-Schwarz),
so it is a continuous linear map `L : H →L C₀(X, ℝ)`. The mean embedding of `μ` is the Riesz
representative of `μ ∘ L`; it depends linearly on `μ`, with norm at most `‖μ‖ * B`. Weak continuity
follows because pairing the mean with a functional `y` of `H` is evaluation of `μ` at a fixed element.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_466990.main := by
  intro X H _ _ _ _ _ _ feature B hB hfeat test htest
  have hbd : ∀ h, ‖test h‖ ≤ B * ‖h‖ := by
    intro h
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (mul_nonneg hB (norm_nonneg _))]
    intro x
    change ‖test h x‖ ≤ _
    rw [htest]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hfeat x) (norm_nonneg _))
  let L : H →ₗ[ℝ] ZeroAtInftyContinuousMap X ℝ :=
    { toFun := test
      map_add' := by
        intro a b
        ext x
        rw [htest]
        change _ = test a x + test b x
        rw [htest, htest, inner_add_right]
      map_smul' := by
        intro c a
        ext x
        rw [htest]
        change _ = c * test a x
        rw [htest, inner_smul_right] }
  let Lc := L.mkContinuous B hbd
  have hLc : ‖Lc‖ ≤ B := LinearMap.mkContinuous_norm_le L hB hbd
  let M : StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ) →ₗ[ℝ] H :=
    { toFun := fun μ => (InnerProductSpace.toDual ℝ H).symm (μ.comp Lc)
      map_add' := by
        intro μ ν
        rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := by
        intro c μ
        apply ext_inner_right ℝ
        intro v
        rw [InnerProductSpace.toDual_symm_apply, RingHom.id_apply, real_inner_smul_left,
          InnerProductSpace.toDual_symm_apply]
        rfl }
  have hM : ∀ μ, ‖M μ‖ ≤ ‖μ‖ * B := by
    intro μ
    change ‖(InnerProductSpace.toDual ℝ H).symm (μ.comp Lc)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le μ Lc).trans
      (mul_le_mul_of_nonneg_left hLc (norm_nonneg _))
  have hin : ∀ μ h, ⟪M μ, h⟫_ℝ = μ (test h) := by
    intro μ h
    change ⟪(InnerProductSpace.toDual ℝ H).symm (μ.comp Lc), h⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  let mean : StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ) →L[ℝ] H :=
    LinearMap.mkContinuous M B (fun μ => (hM μ).trans_eq (mul_comm _ _))
  have hmean : ∀ μ, mean μ = M μ := fun μ => LinearMap.mkContinuous_apply _ _ _ _
  refine ⟨mean, fun μ h => ?_, fun μ => ?_, ?_⟩
  · rw [hmean]
    exact hin μ h
  · rw [hmean]
    exact hM μ
  apply WeakBilin.continuous_of_continuous_eval
  intro y
  have key : ∀ μ : WeakDual ℝ (ZeroAtInftyContinuousMap X ℝ),
      μ (test ((InnerProductSpace.toDual ℝ H).symm y)) =
        (topDualPairing ℝ H).flip (toWeakSpace ℝ H (mean μ.toStrongDual)) y := by
    intro μ
    change _ = y (mean μ.toStrongDual)
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm, hmean, hin]
    rfl
  exact (WeakDual.eval_continuous _).congr key
