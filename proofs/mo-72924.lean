import OMAStatements.S_mo_72924
import Mathlib

/-!
An element of the endomorphism ring is a pair (p, q) with toLaurent p = invert (toLaurent q).
Truncating invert (toLaurent r) gives the constant C (r.coeff 0), so both p and q are the same
constant a, nonzero when the element is nonzero, hence a unit.
For the second part take I = the whole ring and J = (X): X becomes the unit T (-1) on the overlap.
-/

theorem OMA.solution : type_of% @OMA.S_mo_72924.main := by
  intro K _
  have L : ∀ r : Polynomial K, LaurentPolynomial.trunc
      (LaurentPolynomial.invert (Polynomial.toLaurent r)) = Polynomial.C (r.coeff 0) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq, Polynomial.coeff_add, Polynomial.C_add]
    | monomial n c =>
      rw [Polynomial.toLaurent_C_mul_T, map_mul, LaurentPolynomial.invert_C,
        LaurentPolynomial.invert_T, LaurentPolynomial.trunc_C_mul_T]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
        rw [if_neg this, Polynomial.coeff_monomial, if_neg (by omega), map_zero]
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨⟨p, q⟩, h⟩ := e
    have h1 : Polynomial.toLaurent p = LaurentPolynomial.invert (Polynomial.toLaurent q) := h
    have h2 : LaurentPolynomial.invert (Polynomial.toLaurent p) = Polynomial.toLaurent q := by
      rw [h1]
      exact LaurentPolynomial.involutive_invert _
    have hp : p = Polynomial.C (q.coeff 0) := by
      rw [← L q, ← h1]
      exact (LaurentPolynomial.leftInverse_trunc_toLaurent p).symm
    have hq : q = Polynomial.C (p.coeff 0) := by
      rw [← L p, h2]
      exact (LaurentPolynomial.leftInverse_trunc_toLaurent q).symm
    have hpa : p.coeff 0 = q.coeff 0 := by rw [hp, Polynomial.coeff_C_zero]
    have hq' : q = Polynomial.C (q.coeff 0) := by
      rw [← hpa]
      exact hq
    have ha : q.coeff 0 ≠ 0 := by
      intro h0
      apply he
      ext : 1
      exact Prod.ext (show p = 0 by rw [hp, h0, map_zero]) (show q = 0 by rw [hq', h0, map_zero])
    have hmem : (Polynomial.C (q.coeff 0)⁻¹, Polynomial.C (q.coeff 0)⁻¹) ∈ OMA.S_mo_72924.endRing K := by
      show Polynomial.toLaurent (Polynomial.C (q.coeff 0)⁻¹)
        = LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C (q.coeff 0)⁻¹))
      rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, ?_⟩
    ext : 1
    exact Prod.ext
      (show p * Polynomial.C (q.coeff 0)⁻¹ = 1 by
        rw [hp, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1])
      (show q * Polynomial.C (q.coeff 0)⁻¹ = 1 by
        rw [hq', ← Polynomial.C_mul, Polynomial.coeff_C_zero, mul_inv_cancel₀ ha, Polynomial.C_1])
  · refine ⟨⊤, Ideal.span {Polynomial.X}, ?_, Submodule.fg_span_singleton Polynomial.X, ?_,
      Or.inl top_ne_bot, Or.inr ?_⟩
    · rw [← Ideal.span_singleton_one]
      exact Submodule.fg_span_singleton 1
    · rw [Ideal.map_top, Ideal.map_span, Set.image_singleton, eq_comm, Ideal.span_singleton_eq_top]
      show IsUnit (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.X : Polynomial K)))
      rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
      exact LaurentPolynomial.isUnit_T _
    · rw [Ne, Ideal.span_singleton_eq_top]
      exact Polynomial.not_isUnit_X
