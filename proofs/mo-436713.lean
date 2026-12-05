import OMAStatements.S_mo_436713
import Mathlib

/-!
Part 1: conjugating by P does not change the trace of a word, and products of upper triangular
matrices are upper triangular with diagonal the product of the diagonals, hence nonnegative.
Part 2: the word in the A i ⊗ M.map star is M ⊗ M.map star for the word M in the A i, whose trace is
t * conj t with t = trace M, a nonnegative real.
-/

open scoped Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_436713.main := by
  refine ⟨?_, ?_⟩
  · intro m n A P hP w
    have hinv : (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (P : Matrix (Fin n) (Fin n) ℝ) = 1 := P.inv_mul
    have hinv2 : (P : Matrix (Fin n) (Fin n) ℝ) * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 := P.mul_inv
    have hprod : ∀ w : List (Fin m),
        (w.map fun i => (P : Matrix (Fin n) (Fin n) ℝ) * A i *
          (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ)).prod =
        (P : Matrix (Fin n) (Fin n) ℝ) * (w.map A).prod * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
      intro w
      induction w with
      | nil =>
        simp only [List.map_nil, List.prod_nil, mul_one]
        exact hinv2.symm
      | cons a t ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [ih]
        simp only [mul_assoc]
        rw [← mul_assoc (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ), hinv,
          one_mul]
    have htri : ∀ w : List (Fin m),
        Matrix.BlockTriangular (w.map fun i => (P : Matrix (Fin n) (Fin n) ℝ) * A i *
          (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ)).prod id ∧
        ∀ j, 0 ≤ (w.map fun i => (P : Matrix (Fin n) (Fin n) ℝ) * A i *
          (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ)).prod j j := by
      intro w
      induction w with
      | nil =>
        simp only [List.map_nil, List.prod_nil]
        exact ⟨Matrix.blockTriangular_one, fun j => by simp⟩
      | cons a t ih =>
        simp only [List.map_cons, List.prod_cons]
        obtain ⟨h1, h2⟩ := hP a
        obtain ⟨h3, h4⟩ := ih
        refine ⟨h1.mul h3, fun j => ?_⟩
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · exact mul_nonneg (h2 j) (h4 j)
        · intro k _ hkj
          rcases lt_or_gt_of_ne hkj with h | h
          · rw [h1 h, zero_mul]
          · rw [h3 h, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ j) h
    have htr : ((w.map A).prod).trace = (w.map fun i => (P : Matrix (Fin n) (Fin n) ℝ) * A i *
        (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ)).prod.trace := by
      rw [hprod, Matrix.trace_mul_comm, ← mul_assoc, hinv, one_mul]
    rw [htr, Matrix.trace]
    exact Finset.sum_nonneg fun j _ => (htri w).2 j
  · intro m n A w
    have hmap : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, (X * Y).map star = X.map star * Y.map star :=
      fun X Y => Matrix.map_mul (f := starRingEnd ℂ)
    have hk : ∀ w : List (Fin m), (w.map fun i => A i ⊗ₖ (A i).map star).prod =
        (w.map A).prod ⊗ₖ ((w.map A).prod).map star := by
      intro w
      induction w with
      | nil =>
        simp only [List.map_nil, List.prod_nil]
        rw [Matrix.map_one star (by simp) (by simp), Matrix.one_kronecker_one]
      | cons a t ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        rw [hmap, Matrix.mul_kronecker_mul]
    have hstar : ∀ M : Matrix (Fin n) (Fin n) ℂ, (M.map star).trace = star M.trace := by
      intro M
      unfold Matrix.trace
      rw [star_sum]
      rfl
    intro z
    have hz : z = ((w.map A).prod).trace * star ((w.map A).prod).trace := by
      simp only [z, hk, Matrix.trace_kronecker, hstar]
    rw [hz]
    simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    constructor
    · ring
    · nlinarith [sq_nonneg ((w.map A).prod).trace.re, sq_nonneg ((w.map A).prod).trace.im]
