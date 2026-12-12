import OMAStatements.S_mo_114697
import Mathlib

/-!
For an alternating map `u` and a square matrix `M`, `u (fun i => ∑ j, M i j • w j) = det M * u w`
(compose `u` with `Fintype.linearCombination` and use `eq_smul_basis_det` for the standard basis).
With `M = fromBlocks 1 0 C A` this gives `u (v, b') = det A * u (v, b)`. Since `H` vanishes on the
`v r`, the Gram matrix of `b'` is `A * G * Aᵀ`, of determinant `det A ^ 2 * det G`.
The factor `|det A| ≠ 0` cancels.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114697.main := by
  intro V _ _ k m u H v b b' C A hH hb' hA
  have hGL : ∀ (w : Fin k ⊕ Fin m → V) (M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ),
      u (fun i => ∑ j, M i j • w j) = M.det * u w := by
    intro w M
    obtain ⟨R, hR⟩ : ∃ R : Fin k ⊕ Fin m → Fin k ⊕ Fin m → ℝ, ∀ i j, R i j = M i j :=
      ⟨fun i j => M i j, fun _ _ => rfl⟩
    let ψ := u.compLinearMap (Fintype.linearCombination ℝ w)
    have h1 := ψ.eq_smul_basis_det (Pi.basisFun ℝ (Fin k ⊕ Fin m))
    have h2 : ψ R = ψ (Pi.basisFun ℝ (Fin k ⊕ Fin m)) * (Pi.basisFun ℝ (Fin k ⊕ Fin m)).det R :=
      DFunLike.congr_fun h1 R
    have hψM : ψ R = u (fun i => ∑ j, R i j • w j) := rfl
    simp only [hR] at hψM
    have hψe : ψ (Pi.basisFun ℝ (Fin k ⊕ Fin m)) = u w := by
      show u (fun i => Fintype.linearCombination ℝ w (Pi.basisFun ℝ (Fin k ⊕ Fin m) i)) = u w
      congr 1
      funext i
      rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
    have hdet : (Pi.basisFun ℝ (Fin k ⊕ Fin m)).det R = M.det := by
      rw [Module.Basis.det_apply]
      have hT : (Pi.basisFun ℝ (Fin k ⊕ Fin m)).toMatrix R = M.transpose := by
        ext i j
        rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, hR]
        rfl
      rw [hT, Matrix.det_transpose]
    rw [hψM, hψe, hdet] at h2
    rw [h2, mul_comm]
  have hw' : Sum.elim v b' = fun i => ∑ j, Matrix.fromBlocks 1 0 C A i j • Sum.elim v b j := by
    funext i
    rcases i with r | j
    · simp [Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Fintype.sum_sum_type, hb']
  have hU : u (Sum.elim v b') = A.det * u (Sum.elim v b) := by
    rw [hw', hGL, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have Hv1 : ∀ r, H (v r) = 0 := fun r => LinearMap.ext (fun x => (hH r x).1)
  have Hrow : ∀ i, H (b' i) = ∑ s, A i s • H (b s) := by
    intro i
    rw [hb' i, map_add, map_sum, map_sum]
    simp only [map_smul, Hv1, smul_zero, Finset.sum_const_zero, zero_add]
  have Hcol : ∀ x j, H x (b' j) = ∑ t, A j t * H x (b t) := by
    intro x j
    have hv : ∀ r, H x (v r) = 0 := fun r => (hH r x).2
    rw [hb' j, map_add, map_sum, map_sum]
    simp only [map_smul, hv, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
  have E : ∀ i j, H (b' i) (b' j) = ∑ s, ∑ t, A i s * A j t * H (b s) (b t) := by
    intro i j
    rw [Hrow i, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, Hcol, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hG : (Matrix.of fun i j => H (b' i) (b' j))
      = A * (Matrix.of fun i j => H (b i) (b j)) * A.transpose := by
    ext i j
    rw [Matrix.of_apply, E]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hU, hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have habs : |A.det * (Matrix.of fun i j => H (b i) (b j)).det * A.det|
      = |A.det| * |A.det| * |(Matrix.of fun i j => H (b i) (b j)).det| := by
    rw [abs_mul, abs_mul]
    ring
  rw [habs, Real.sqrt_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_mul_self (abs_nonneg _), abs_mul]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hA)
