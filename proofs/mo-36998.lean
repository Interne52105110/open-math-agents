import OMAStatements.S_mo_36998
import Mathlib

/-!
Write L = T - S. Since L is complex linear, L c = c • L 1, so the amplified block matrix of M is
the Kronecker product of M with L 1: it is positive semidefinite when L 1 is. Conversely, taking
n = 1 and M = 1, the matrix L 1 is a principal submatrix of the amplified matrix.
-/

open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_36998.main := by
  intro d T S
  constructor
  · intro h
    have h1 := (h 1 1 Matrix.PosSemidef.one).submatrix (fun a : Fin d => ((0 : Fin 1), a))
    convert h1 using 1
    ext i j
    show (T - S) 1 i j = (T - S) ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) i j
    rw [Matrix.one_apply_eq]
  · intro h n M hM
    have e : (fun (i j : Fin n × Fin d) => (T - S) (M i.1 j.1) i.2 j.2) =
        Matrix.kroneckerMap (· * ·) M ((T - S) 1) := by
      ext i j
      show (T - S) (M i.1 j.1) i.2 j.2 = _
      have hs := map_smul (T - S) (M i.1 j.1) (1 : ℂ)
      simp only [smul_eq_mul, mul_one] at hs
      rw [Matrix.kroneckerMap_apply, hs, Matrix.smul_apply, smul_eq_mul]
    rw [e]
    exact hM.kronecker h
