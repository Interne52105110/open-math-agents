import OMAStatements.S_mo_405753
import Mathlib

/-!
Put `A = ρ(ι v)`; then `A * A = 1`. Since `n ≥ 3` and `∑ v_i² = 1`, some coordinate has
`v_j² ≠ 1`; with `C = ρ(ι e_j)` and `B = C - v_j • A` (the image of the vector `e_j - v_j v`,
orthogonal to `v`) one gets `B * B = (1 - v_j²) • 1`, so `B` is invertible, and `A * B = -B * A`.
Hence `(A - 1) * B = (-B) * (A + 1)`, so `A - 1` and `A + 1` have the same rank. Because
`A * A = 1`, the kernel of `A - 1` is the range of `A + 1`, and rank-nullity for `A - 1` gives
`2 * dim ker (A - 1) = N`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_405753.main := by
  intro n N hn ρ v hv
  have hsq : ∀ u : Fin n → ℝ,
      ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) u) * ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) u)
        = (∑ i, u i ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    intro u
    rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    congr 1
    simp [QuadraticMap.weightedSumSquares_apply, pow_two]
  obtain ⟨j, hj⟩ : ∃ j, v j ^ 2 ≠ 1 := by
    by_contra hcon
    have h' : ∀ j, v j ^ 2 = 1 := fun j => by_contra fun hj => hcon ⟨j, hj⟩
    have h1 : (n : ℝ) = 1 := by
      rw [← hv, Finset.sum_congr rfl fun i _ => h' i]
      simp
    have h2 : n = 1 := by exact_mod_cast h1
    omega
  obtain ⟨A, hA⟩ : ∃ A, A = ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) v) := ⟨_, rfl⟩
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = ρ (CliffordAlgebra.ι (OMA.S_mo_405753.Q n) (Pi.single j (1 : ℝ))) :=
    ⟨_, rfl⟩
  rw [← hA]
  have hAA : A * A = 1 := by
    rw [hA, hsq v, hv, one_smul]
  have hCC : Cm * Cm = 1 := by
    have h1 : ∑ i, (Pi.single j (1 : ℝ) : Fin n → ℝ) i ^ 2 = 1 := by
      have h2 : ∀ i, (Pi.single j (1 : ℝ) : Fin n → ℝ) i ^ 2 = (Pi.single j (1 : ℝ) : Fin n → ℝ) i := by
        intro i
        by_cases h : i = j
        · subst h
          rw [Pi.single_eq_same, one_pow]
        · rw [Pi.single_eq_of_ne h]
          ring
      rw [Finset.sum_congr rfl fun i _ => h2 i, Fintype.sum_pi_single']
    rw [hCm, hsq, h1, one_smul]
  have hS : A * Cm + Cm * A = (2 * v j) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have h1 : ∑ i, (v + Pi.single j (1 : ℝ) : Fin n → ℝ) i ^ 2 = 2 + 2 * v j := by
      have h2 : ∀ i, (v + Pi.single j (1 : ℝ) : Fin n → ℝ) i ^ 2
          = v i ^ 2 + (2 * v j + 1) * (Pi.single j (1 : ℝ) : Fin n → ℝ) i := by
        intro i
        rw [Pi.add_apply]
        by_cases h : i = j
        · subst h
          rw [Pi.single_eq_same]
          ring
        · rw [Pi.single_eq_of_ne h]
          ring
      rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, ← Finset.mul_sum, hv,
        Fintype.sum_pi_single']
      ring
    have h3 := hsq (v + Pi.single j (1 : ℝ))
    rw [map_add, map_add, ← hA, ← hCm, h1] at h3
    have h4 : (A + Cm) * (A + Cm) = A * A + (A * Cm + Cm * A) + Cm * Cm := by
      rw [add_mul, mul_add, mul_add]
      abel
    rw [h4, hAA, hCC] at h3
    have h5 : A * Cm + Cm * A = (2 + 2 * v j) • (1 : Matrix (Fin N) (Fin N) ℂ) - 1 - 1 := by
      rw [← h3]
      abel
    rw [h5]
    module
  have hCA : Cm * A = (2 * v j) • (1 : Matrix (Fin N) (Fin N) ℂ) - A * Cm := eq_sub_of_add_eq' hS
  have hc : (1 - v j ^ 2 : ℝ) ≠ 0 := fun h => hj (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = Cm - v j • A := ⟨_, rfl⟩
  have hBB : B * B = (1 - v j ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hB]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hCC, hAA, hCA]
    module
  have hAB : A * B = -(B * A) := by
    rw [hB]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hAA, hCA]
    module
  have hBinv : B * ((1 - v j ^ 2)⁻¹ • B) = 1 := by
    rw [mul_smul_comm, hBB, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hBu : IsUnit B.det := Matrix.isUnit_det_of_right_inverse hBinv
  have hBu' : IsUnit (-B).det := by
    refine Matrix.isUnit_det_of_right_inverse (B := -((1 - v j ^ 2)⁻¹ • B)) ?_
    rw [neg_mul_neg, hBinv]
  have hcomm : (A - 1) * B = (-B) * (A + 1) := by
    rw [sub_mul, one_mul, neg_mul, mul_add, mul_one, hAB, neg_add]
    abel
  have hrank : (A - 1).rank = (A + 1).rank := by
    rw [← Matrix.rank_mul_eq_left_of_isUnit_det B (A - 1) hBu, hcomm,
      Matrix.rank_mul_eq_right_of_isUnit_det (-B) (A + 1) hBu']
  have hker : LinearMap.ker (Matrix.toLin' (A - 1)) = LinearMap.range (Matrix.toLin' (A + 1)) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range, Matrix.toLin'_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    constructor
    · intro hx
      refine ⟨(2 : ℂ)⁻¹ • x, ?_⟩
      rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hx,
        ← add_smul]
      norm_num
    · rintro ⟨y, rfl⟩
      rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec, add_comm]
  have ha : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - 1))) = (A + 1).rank := by
    rw [hker]
    rfl
  have hb : (A - 1).rank + Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - 1))) = N := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (A - 1))
    rw [Module.finrank_fin_fun] at h1
    exact h1
  omega
