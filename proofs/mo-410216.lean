import OMAStatements.S_mo_410216
import Mathlib

/-!
`X` is irreducible and does not divide `X ^ 2 - 2` (constant coefficient `-2`), and `2` is a unit,
so `X ^ 2 - 2` and `2 X` are coprime. The factorization is a ring identity, and both factors have
degree two, so they are not units.
-/

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  intro X
  have hX : IsCoprime (X ^ 2 - 2) X := by
    refine ((Polynomial.irreducible_X (R := ℚ)).coprime_iff_not_dvd.mpr ?_).symm
    rw [Polynomial.X_dvd_iff]
    simp [X]
  have h2 : IsUnit (2 : Polynomial ℚ) := by
    rw [← map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  refine ⟨(isCoprime_mul_unit_left_right h2 (X ^ 2 - 2) X).mpr hX, by ring, ?_, ?_⟩
  · intro h
    have hd : (X ^ 2 - 2 * X + 2 : Polynomial ℚ).natDegree = 2 := by
      show (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2
      compute_degree!
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  · intro h
    have hd : (X ^ 2 + 2 * X + 2 : Polynomial ℚ).natDegree = 2 := by
      show (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2
      compute_degree!
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
