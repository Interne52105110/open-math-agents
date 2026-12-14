import OMAStatements.S_mo_224628
import Mathlib

/-!
Move a shifted operator across its metric pairing. Positivity excludes both obstructions. Pull back the Euclidean metric by a diagonalizing matrix, and use a square-zero matrix for the final example.
-/

open OMA.S_mo_224628 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_224628.main := by
  have pair {n : ℕ} (R g : Matrix (Fin n) (Fin n) ℝ) (hg : CompatibleMetric R g)
      (a : ℝ) (v : Fin n → ℝ) :
      let A := R - a • (1 : Matrix (Fin n) (Fin n) ℝ)
      (A *ᵥ v) ⬝ᵥ (g *ᵥ (A *ᵥ v)) = v ⬝ᵥ (g *ᵥ ((A ^ 2) *ᵥ v)) := by
    intro A
    have sym : (g * A)ᵀ = g * A := by
      unfold A
      rw [mul_sub, mul_smul_comm, mul_one, transpose_sub, transpose_smul, hg.2.eq, hg.1.1.eq]
    have eq : Aᵀ * g = g * A := by
      rw [transpose_mul, hg.1.1.eq] at sym
      exact sym
    calc
      _ = (v ᵥ* Aᵀ) ⬝ᵥ (g *ᵥ (A *ᵥ v)) := by rw [vecMul_transpose]
      _ = _ := by
        rw [← dotProduct_mulVec, mulVec_mulVec _ Aᵀ g, eq, ← mulVec_mulVec,
          mulVec_mulVec v A A, pow_two]
  have noJordan (n : ℕ) (R g : Matrix (Fin n) (Fin n) ℝ) (hg : CompatibleMetric R g)
      (a : ℝ) (v : Fin n → ℝ) (h : ((R - a • 1) ^ 2) *ᵥ v = 0) :
      (R - a • 1) *ᵥ v = 0 := by
    by_contra hn
    have hp := hg.1.2 _ hn
    rw [pair R g hg a v, h, mulVec_zero, dotProduct_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨?_, ?_, ?_⟩
  · intro n R g hg
    refine ⟨noJordan n R g hg, ?_⟩
    intro a b v hb h
    by_contra hv
    let A := R - a • (1 : Matrix (Fin n) (Fin n) ℝ)
    have nn : 0 ≤ (A *ᵥ v) ⬝ᵥ (g *ᵥ (A *ᵥ v)) := by
      by_cases hz : A *ᵥ v = 0
      · rw [hz, zero_dotProduct]
      · exact (hg.1.2 _ hz).le
    have e := congrArg (fun w => v ⬝ᵥ (g *ᵥ w)) h
    rw [add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← pair R g hg a v, mulVec_zero, dotProduct_zero] at e
    exact (add_pos_of_nonneg_of_pos nn (mul_pos (sq_pos_of_ne_zero hb) (hg.1.2 v hv))).ne' e
  · rintro n R ⟨P, d, h⟩
    have cancel : P⁻¹.val * P.val = 1 := P.inv_val
    have eq : P.val * R = diagonal d * P.val := by
      rw [← h, mul_assoc, cancel, mul_one]
    refine ⟨P.valᵀ * P.val, ⟨?_, ?_⟩, ?_⟩
    · show (P.valᵀ * P.val)ᵀ = _
      rw [transpose_mul, transpose_transpose]
    · intro v hv
      have hn : P.val *ᵥ v ≠ 0 := by
        intro hz
        apply hv
        calc
          v = P⁻¹.val *ᵥ (P.val *ᵥ v) := by rw [mulVec_mulVec, cancel, one_mulVec]
          _ = 0 := by rw [hz, mulVec_zero]
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
    · rw [mul_assoc, eq]
      show (P.valᵀ * (diagonal d * P.val))ᵀ = _
      simp [transpose_mul, mul_assoc]
  · intro n hn
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have ne : j ≠ i := by simp [i, j]
    let R : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j 1
    let v : Fin n → ℝ := fun _ => 1
    refine ⟨R, fun g hg => ?_⟩
    have hz : R *ᵥ (R *ᵥ v) = 0 := by simp [R, single_mulVec, ne]
    have e := noJordan n R g hg 0 v (by simpa [pow_two, mulVec_mulVec] using hz)
    have hi := congrFun e i
    simp [R, v, single_mulVec] at hi