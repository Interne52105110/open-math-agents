import OMAStatements.S_mo_384481
import Mathlib

/-!
The left term and the complement of the right term are conjugate
after changing charts. Their determinants therefore agree. Inversion
preserves the constant coefficient, but the determinants at zero differ.
-/

open OMA.S_mo_384481 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_384481.main := by
  rintro k _ n _ A B R _ _ _ C ⟨a, b, hab⟩
  have he := congrArg C.mR hab
  rw [map_add, map_one, C.glueLeft] at he
  have hm : toLaurent.mapMatrix (C.mA (C.t * a)) * C.U =
      C.U * (atInfinity k).mapMatrix (1 - C.mB (C.u * b)) := by
    rw [eq_sub_of_add_eq he, sub_mul, one_mul, C.glueRight, map_sub, map_one, mul_sub, mul_one]
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm C.U.det] at hd
  have hu : C.U.det ≠ 0 := by
    have h := congrArg Matrix.det C.inv
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hh := mul_right_cancel₀ hu hd
  rw [← RingHom.map_det, ← RingHom.map_det] at hh
  have hz (p : Polynomial k) : (toLaurent p).coeff 0 = constantCoeff p :=
    Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective p.toFinsupp.coeff 0
  have e := congrArg (fun p : LaurentPolynomial k => p.coeff 0) hh
  change (toLaurent _).coeff 0 = (LaurentPolynomial.invert (toLaurent _)).coeff 0 at e
  rw [LaurentPolynomial.invert_apply, neg_zero, hz, hz, RingHom.map_det, RingHom.map_det] at e
  have hX : constantCoeff.mapMatrix ((X : Polynomial k) • (1 : Matrix (Fin n) (Fin n) (Polynomial k))) = 0 := by
    ext i j
    change constantCoeff ((X : Polynomial k) * (1 : Matrix (Fin n) (Fin n) (Polynomial k)) i j) = (0 : k)
    rw [map_mul, show constantCoeff (X : Polynomial k) = 0 from coeff_X_zero, zero_mul]
  rw [map_mul C.mA, C.coordA, map_mul, hX, zero_mul, Matrix.det_zero,
    map_sub, map_one, map_mul C.mB, C.coordB, map_mul, hX, zero_mul, sub_zero, Matrix.det_one] at e
  exact zero_ne_one e
