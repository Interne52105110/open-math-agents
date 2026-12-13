import OMAStatements.S_mo_278981
import Mathlib

/-!
After grouping real and imaginary coordinates, shear the complexified
matrix into block triangular form with diagonal blocks H and its transpose.
Hermitian symmetry also makes the determinant real.
-/

open OMA.S_mo_278981 Matrix Complex in
theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H h
  have hs : star H.det = H.det := (det_conjTranspose H).symm.trans (congrArg det h.eq)
  have hi : H.det.im = 0 := by
    have hh := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at hh
    linarith
  refine ⟨hi, ?_⟩
  let e : (Fin m ⊕ Fin m) ≃ Fin m × Fin 2 :=
    { toFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
      invFun := fun p => if p.2 = 0 then .inl p.1 else .inr p.1
      left_inv := by intro i; cases i <;> rfl
      right_inv := by rintro ⟨i,j⟩; fin_cases j <;> rfl }
  let A : Matrix (Fin m) (Fin m) ℂ := fun i j => (H i j).re
  let B : Matrix (Fin m) (Fin m) ℂ := fun i j => (H i j).im
  have hb : (ofRealHom.mapMatrix (Hreal H)).submatrix e e = fromBlocks A (-B) B A := by
    ext i j
    cases i <;> cases j <;> simp [e, Hreal, A, B, RingHom.mapMatrix_apply] <;> rfl
  let T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    fromBlocks 1 (I • (1 : Matrix (Fin m) (Fin m) ℂ)) 0 1
  have ht : T.det = 1 := by simp [T]
  have hm : T * fromBlocks A (-B) B A = fromBlocks H 0 B Hᵀ * T := by
    simp only [T, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    · ext i j
      change ((H i j).re : ℂ) + I * (H i j).im = H i j
      rw [mul_comm, re_add_im]
    · ext i j
      change -((H i j).im : ℂ) + I * (H i j).re = I * H i j
      apply Complex.ext <;> simp
    · ext i j
      change ((H i j).re : ℂ) = I * (H i j).im + H j i
      rw [← h.apply j i]
      apply Complex.ext <;> simp
  have hd := congrArg det hm
  rw [det_mul, det_mul, ht, one_mul, mul_one, det_fromBlocks_zero₁₂, det_transpose] at hd
  apply ofRealHom.injective
  rw [RingHom.map_det, ← det_submatrix_equiv_self e, hb, hd, map_pow]
  change H.det * H.det = (H.det.re : ℂ) ^ 2
  rw [← sq, show (H.det.re : ℂ) = H.det by apply Complex.ext <;> simp [hi]]
