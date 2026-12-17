import OMAStatements.S_mo_186138
import Mathlib

/-!
Truncation removes every inverted monomial after the negative shift.
The two coordinate sections are represented by one and X.
-/

open OMA.S_mo_186138 LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_186138.main := by
  intro K _
  have van (b : Polynomial K) :
      trunc (invert (Polynomial.toLaurent b) * T (-1)) = 0 := by
    induction b using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, add_mul, map_add, hf, hg, zero_add]
    | monomial n a =>
      rw [Polynomial.toLaurent_C_mul_T, map_mul invert, invert_C, invert_T, mul_T_assoc,
        trunc_C_mul_T, if_neg (by omega)]
  have dual (a b : Polynomial K) (h : DualPair a b) : a = 0 ∧ b = 0 := by
    unfold DualPair at h
    have ha := congrArg trunc h
    rw [Polynomial.trunc_toLaurent, van] at ha
    rw [ha, map_zero, eq_comm, mul_eq_zero] at h
    refine ⟨ha, ?_⟩
    rcases h with h | h
    · exact Polynomial.toLaurent_injective (invert.injective (by simpa using h))
    · exact ((isUnit_T (-1) : IsUnit (T (-1) : LaurentPolynomial K)).ne_zero h).elim
  refine ⟨⟨1, Polynomial.X, Polynomial.X, 1, ?_, ?_, ⟨1, 0, by simp⟩,
    ⟨0, 1, by simp⟩⟩, dual, ?_⟩
  · simp [SectionPair]
  · unfold SectionPair
    rw [map_one, map_one, Polynomial.toLaurent_X, ← T_add, add_neg_cancel, T_zero]
  · rintro ⟨a, b, c, d, h, k, ⟨u, v, e⟩, _⟩
    simp [(dual a c h).1, (dual b d k).1] at e
