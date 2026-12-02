import OMAStatements.S_arxiv_2104_15128
import Mathlib

/-!
Let p be the determinant polynomial. Evaluation at x commutes with the
determinant, so p.eval x is the norm of x • N + T ^ 2. Writing
p = p.divX * X + C (p.coeff 0) and evaluating at -4 and at 0 gives
p.eval (-4) = -4 * p.divX.eval (-4) + norm (T ^ 2), and
norm (T ^ 2) = norm T ^ 2, while (-4) • N + T ^ 2 = T ^ 2 - 4 * N.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  have h1 : ∀ x : A, (OMA.S_arxiv_2104_15128.normPolynomial b T N).eval x =
      Algebra.norm A (x • N + T ^ 2) := by
    intro x
    rw [Algebra.norm_eq_matrix_det b, OMA.S_arxiv_2104_15128.normPolynomial,
      ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, map_add, map_smul]
    ring
  have h2 := congrArg (Polynomial.eval (-4 : A))
    (Polynomial.divX_mul_X_add (OMA.S_arxiv_2104_15128.normPolynomial b T N))
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coeff_zero_eq_eval_zero, h1, h1, zero_smul, zero_add, map_pow] at h2
  have h3 : (-4 : A) • N + T ^ 2 = T ^ 2 - 4 * N := by
    rw [Algebra.smul_def, map_neg, map_ofNat]
    ring
  rw [h3] at h2
  linear_combination h2
