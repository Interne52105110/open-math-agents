import OMAStatements.S_mo_225490
import Mathlib

/-!
The trace-free part of a block diagonal matrix with identical blocks is the block diagonal
matrix of the trace-free parts (the trace and the dimension are both multiplied by `n`).
A block diagonal matrix with identical blocks `B` acts on each column slice separately, so its
L2 operator norm is at most `‖B‖`.
-/

open scoped Matrix.Norms.L2Operator in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_225490.main := by
  intro r n _ hn0 A
  have hb : ∀ B : Matrix (Fin r) (Fin r) ℂ,
      ‖Matrix.blockDiagonal (fun _ : Fin n => B)‖ ≤ ‖B‖ := by
    intro B
    set T := Matrix.toEuclideanCLM (n := Fin r × Fin n) (𝕜 := ℂ)
      (Matrix.blockDiagonal (fun _ : Fin n => B))
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine T.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hk : ∀ k : Fin n, ∑ i, ‖(B *ᵥ fun j => x (j, k)) i‖ ^ 2
        ≤ ‖B‖ ^ 2 * ∑ j, ‖x (j, k)‖ ^ 2 := by
      intro k
      have h1 := Matrix.l2_opNorm_mulVec B (WithLp.toLp 2 (fun j => x (j, k)))
      have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      simp only [mul_pow, EuclideanSpace.norm_sq_eq] at h2
      simpa using h2
    have hT : ∀ i k, T x (i, k) = (B *ᵥ fun j => x (j, k)) i := by
      intro i k
      simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    calc ‖T x‖ ^ 2 = ∑ k : Fin n, ∑ i, ‖(B *ᵥ fun j => x (j, k)) i‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
          simp only [hT]
      _ ≤ ∑ k : Fin n, ‖B‖ ^ 2 * ∑ j, ‖x (j, k)‖ ^ 2 := Finset.sum_le_sum fun k _ => hk k
      _ = (‖B‖ * ‖x‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq x, Fintype.sum_prod_type_right, Finset.mul_sum]
  have ha : OMA.S_mo_225490.traceFree (Matrix.blockDiagonal (fun _ : Fin n => A))
      = Matrix.blockDiagonal (fun _ : Fin n => OMA.S_mo_225490.traceFree A) := by
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hs : (Matrix.blockDiagonal (fun _ : Fin n => A)).trace
        / (Fintype.card (Fin r × Fin n) : ℂ) = A.trace / (Fintype.card (Fin r) : ℂ) := by
      rw [Matrix.trace_blockDiagonal, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_comm (r : ℂ),
        mul_div_mul_left _ _ hn]
    unfold OMA.S_mo_225490.traceFree
    rw [hs]
    symm
    calc Matrix.blockDiagonal (fun _ : Fin n => A - (A.trace / (Fintype.card (Fin r) : ℂ)) • 1)
        = Matrix.blockDiagonal ((fun _ : Fin n => A)
            - (A.trace / (Fintype.card (Fin r) : ℂ)) • (1 : Fin n → Matrix (Fin r) (Fin r) ℂ)) :=
          rfl
      _ = Matrix.blockDiagonal (fun _ : Fin n => A)
            - (A.trace / (Fintype.card (Fin r) : ℂ)) •
              Matrix.blockDiagonal (1 : Fin n → Matrix (Fin r) (Fin r) ℂ) := by
          rw [Matrix.blockDiagonal_sub, Matrix.blockDiagonal_smul]
      _ = _ := by rw [Matrix.blockDiagonal_one]
  rw [ha]
  exact hb _
