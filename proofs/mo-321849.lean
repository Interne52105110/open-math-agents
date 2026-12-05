import OMAStatements.S_mo_321849
import Mathlib

/-!
x² is the class of X², which lies in the ideal. If x were zero, X² would divide X, and the
degree bound for divisors would give 2 ≤ 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  intro I x
  constructor
  · intro h
    have hm : (Polynomial.X : Polynomial ℂ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
    have hd : (Polynomial.X : Polynomial ℂ) ^ 2 ∣ Polynomial.X := Ideal.mem_span_singleton.mp hm
    have hle := Polynomial.natDegree_le_of_dvd hd Polynomial.X_ne_zero
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hle
    omega
  · have hm : (Polynomial.X : Polynomial ℂ) ^ 2 ∈ I := Ideal.subset_span (Set.mem_singleton _)
    change (Ideal.Quotient.mk I Polynomial.X) ^ 2 = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
