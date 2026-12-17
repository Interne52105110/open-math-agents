import OMAStatements.S_mo_295657
import Mathlib

/-!
Compare constant coefficients and cancel a unit. In characteristic two
the defining equation is a square. Evaluation at one excludes invertibility.
-/

open OMA.S_mo_295657 LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_295657.main := by
  have frame (B : Type) [CommRing B] (u : B) : HasFrame u ↔ u ^ 2 = 1 := by
    constructor
    · rintro ⟨f, g, _, hg, e, h⟩
      have coeff (p : Polynomial B) : (Polynomial.toLaurent p).coeff 0 = p.coeff 0 := by
        induction p using Polynomial.induction_on' with
        | add f g hf hg => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, Polynomial.coeff_add]
        | monomial n a =>
          rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, Polynomial.coeff_monomial]
          simp
      have unit : IsUnit (g.coeff 0) := hg.map Polynomial.constantCoeff
      apply unit.mul_left_inj.mp
      rw [← h, one_mul, ← coeff, e, invert_apply, neg_zero, coeff]
    · intro h
      exact ⟨1, 1, isUnit_one, isUnit_one, by simp, by rw [h, one_mul]⟩
  refine ⟨frame, ?_⟩
  intro K _ hk
  let t : LaurentPolynomial K := T 1
  let I := Ideal.span ({(t - 1)^2} : Set (LaurentPolynomial K))
  have two : (1 : LaurentPolynomial K) + 1 = 0 := by
    simpa using congrArg (algebraMap K (LaurentPolynomial K)) hk
  have sq : (t - 1)^2 = t^2 - 1 := by
    linear_combination (1 - t) * two
  have mem : (t - 1)^2 ∈ I := Ideal.subset_span (Set.mem_singleton _)
  refine ⟨inferInstance, isUnit_T _, ?_, ?_, ?_⟩
  · intro J
    rw [frame, ← sub_eq_zero, ← map_pow, ← map_one (Ideal.Quotient.mk J),
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_le_iff_mem, sq]
  · intro h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have ne : t - 1 ≠ 0 := by
      intro he
      have eq := congrArg (fun f : LaurentPolynomial K => f.coeff 1) (sub_eq_zero.mp he)
      change (T 1 : LaurentPolynomial K).coeff 1 = (1 : LaurentPolynomial K).coeff 1 at eq
      rw [← T_zero, T_apply, T_apply] at eq
      norm_num at eq
    have e : 1 = (t - 1) * b := by
      apply mul_left_cancel₀ ne
      rw [mul_one, ← mul_assoc, ← pow_two (t - 1)]
      exact hb
    have bad := congrArg (eval₂ (RingHom.id K) (1 : Kˣ)) e
    simp [t, eval₂_T] at bad
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr mem
