import OMAStatements.S_mo_256596
import Mathlib

/-!
Express the action as a Kronecker sum. Its mixed products commute and skewness follows by swapping the two summation indices.
-/

open OMA.S_mo_256596 in
open scoped Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_256596.main := by
  constructor
  · intro g _ _ m n V W hv hw sv sw
    have form (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
        leibnizMatrix A B =
          A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ B := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp [leibnizMatrix, Matrix.one_apply, mul_ite, ite_mul]
    constructor
    · intro x y
      simp only [form, hv, hw, add_mul, mul_add, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply]
      ring
    · intro x u v
      let A := leibnizMatrix (V x) (W x)
      have skew (i j : Fin m × Fin n) : star (A j i) = -A i j := by
        by_cases h : i.1 = j.1 <;> by_cases k : i.2 = j.2 <;>
          simp only [A, leibnizMatrix, show (j.2 = i.2) = (i.2 = j.2) from propext eq_comm,
            show (j.1 = i.1) = (i.1 = j.1) from propext eq_comm, h, k, if_true, if_false, star_add, star_zero,
            sv, sw, neg_add_rev] <;> abel
      change stdInner (A.mulVec u) v + stdInner u (A.mulVec v) = 0
      simp only [stdInner, Matrix.mulVec, dotProduct, star_sum, star_mul, skew,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j _
      ring
  · intro g _ _ V _ _ _ ρ hs U hu
    refine ⟨?_, U.inf_orthogonal_eq_bot, U.sup_orthogonal_of_hasOrthogonalProjection⟩
    intro x v hv u h
    have e := hs x u v
    rw [hv _ (hu x u h), zero_add] at e
    exact e
