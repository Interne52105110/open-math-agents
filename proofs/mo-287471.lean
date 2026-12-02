import OMAStatements.S_mo_287471
import Mathlib

/-!
Take `A = 1` and `D = (X ^ 2 + 1) 1`. At a real point `t` both evaluate to positive definite
matrices, namely the identity and `(t ^ 2 + 1)` times the identity. If `A = U D U^*` then taking
determinants shows that `(X ^ 2 + 1) ^ n` divides `1`, so `X ^ 2 + 1` would be a unit of the
polynomial ring, which is impossible since it has degree two.
-/

open Polynomial ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_287471.main := by
  intro n hn
  refine ⟨1, fun _ => X ^ 2 + C 1, ?_, ?_, ?_⟩
  · intro t
    rw [Matrix.map_one (Polynomial.eval (t : ℂ)) Polynomial.eval_zero Polynomial.eval_one]
    exact Matrix.PosDef.one
  · intro t
    rw [Matrix.diagonal_map (f := Polynomial.eval (t : ℂ)) Polynomial.eval_zero,
      Matrix.posDef_diagonal_iff]
    intro _
    have h : Polynomial.eval (t : ℂ) (X ^ 2 + C 1 : ℂ[X]) = ((t ^ 2 + 1 : ℝ) : ℂ) := by
      simp
    show (0 : ℂ) < Polynomial.eval (t : ℂ) (X ^ 2 + C 1 : ℂ[X])
    rw [h]
    exact Complex.zero_lt_real.2 (by positivity)
  · rintro ⟨U, hU⟩
    have hdet := congrArg Matrix.det hU
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_const,
      Finset.card_fin] at hdet
    have hmul : (X ^ 2 + C 1 : ℂ[X]) ^ n *
        (U.det * (U.map (Polynomial.map (starRingEnd ℂ))).transpose.det) = 1 := by
      linear_combination (-1 : ℂ[X]) * hdet
    have hunit : IsUnit ((X ^ 2 + C 1 : ℂ[X]) ^ n) := IsUnit.of_mul_eq_one _ hmul
    have hP : IsUnit (X ^ 2 + C 1 : ℂ[X]) := (isUnit_pow_iff hn.ne').1 hunit
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hP
    rw [Polynomial.natDegree_X_pow_add_C] at h0
    exact two_ne_zero h0
