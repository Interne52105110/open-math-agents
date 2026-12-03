import OMAStatements.S_mo_381579
import Mathlib

/-!
QR decomposition of B := A * P via the Gram-Schmidt orthonormal basis b of the columns of B:
Q has the vectors b j as columns, R := Qᵀ * B. Orthonormality gives Qᵀ * Q = 1, hence Q * Qᵀ = 1
and Q * R = B; the entry R i j is the inner product of b i with column j, zero for j < i.
-/

open Matrix InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_381579.main := by
  intro n A σ
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin n),
      inner ℝ x y = ∑ k, y.ofLp k * x.ofLp k := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  let B : Matrix (Fin n) (Fin n) ℝ := A * σ.permMatrix ℝ
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (fun k => B k i)
  let b := gramSchmidtOrthonormalBasis h f
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j => (b j).ofLp k
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hij := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [hinner] at hij
    refine Eq.trans ?_ hij
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hR : (Qᵀ * B).IsUpperTriangular := by
    intro i j hij
    have key := gramSchmidtOrthonormalBasis_inv_triangular h f hij
    rw [hinner] at key
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ key
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hQR : Q * (Qᵀ * B) = B := by
    rw [← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  exact ⟨Q, Qᵀ * B, hQ, hR, hQR.symm⟩
