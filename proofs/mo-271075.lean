import OMAStatements.S_mo_271075
import Mathlib

/-!
Take the coefficientwise filtration condition as carrier. Convolution proves multiplicative closure and monomials lift each filtered element.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_271075.main := by
  intro k A _ _ _ F hm ho hp
  let R : Subalgebra k (Polynomial A) :=
    { carrier := {p | ∀ n, p.coeff n ∈ F n}
      add_mem' := by
        intro p q ha hb n
        rw [coeff_add]
        exact (F n).add_mem (ha n) (hb n)
      zero_mem' := by intro n; simp
      one_mem' := by
        intro n
        by_cases h : n = 0
        · simpa [h] using ho
        · simp [coeff_one, h]
      mul_mem' := by
        intro p q ha hb n
        rw [coeff_mul]
        apply Submodule.sum_mem
        intro ij hij
        have h := hp _ _ _ (ha ij.1) _ (hb ij.2)
        rwa [show ij.1 + ij.2 = n by simpa using hij] at h
      algebraMap_mem' := by
        intro r n
        rw [Polynomial.algebraMap_apply, coeff_C]
        split
        · simpa [Algebra.smul_def] using (F n).smul_mem r (hm (Nat.zero_le n) ho)
        · exact (F n).zero_mem }
  refine ⟨R, fun _ => Iff.rfl, ?_, ?_⟩
  · intro n
    rw [coeff_X]
    split
    · exact hm (Nat.zero_le n) ho
    · exact (F n).zero_mem
  · intro n a ha
    refine ⟨monomial n a, ?_, by simp [eval_monomial]⟩
    intro m
    by_cases h : n = m
    · subst m
      simpa using ha
    · rw [coeff_monomial, if_neg h]
      exact (F m).zero_mem
