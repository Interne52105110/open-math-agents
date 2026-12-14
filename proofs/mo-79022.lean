import OMAStatements.S_mo_79022
import Mathlib

/-!
Use the values on upper triangular matrix units as the transposed entries.
Expanding the argument in these units proves existence and testing each unit proves uniqueness.
-/

open OMA.S_mo_79022 in
theorem OMA.solution : type_of% @OMA.S_mo_79022.main := by
  intro k _ n φ
  let e (i j : Fin n) : nPlus k n :=
    ⟨Matrix.of fun a b => if a = i ∧ b = j ∧ i < j then 1 else 0, by
      intro a b h
      simp only [Matrix.of_apply]
      exact if_neg (by rintro ⟨rfl,rfl,hlt⟩; exact hlt.not_ge h)⟩
  let Y : nMinus k n := ⟨Matrix.of fun i j => φ (e j i), by
    intro i j h
    have hz : e j i = 0 := by
      apply Subtype.ext
      ext a b
      simp [e, not_lt.mpr h]
    change φ (e j i) = 0
    rw [hz, map_zero]⟩
  refine ⟨Y, ?_, ?_⟩
  · intro X
    have ex : X = ∑ i, ∑ j, X.val i j • e i j := by
      apply Subtype.ext
      ext a b
      by_cases hab : a < b
      · simp [Matrix.sum_apply, e, ite_and, hab]
      · simp [Matrix.sum_apply, e, ite_and, hab,
          X.property a b (le_of_not_gt hab)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    change φ X = ∑ i, ∑ j, X.val i j * φ (e i j)
    conv => lhs; rw [ex]
    simp [map_sum]
  · intro Z h
    apply Subtype.ext
    ext i j
    by_cases hj : j < i
    · change Z.val i j = φ (e j i)
      rw [h]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, e, hj, ite_and]
    · exact (Z.property i j (le_of_not_gt hj)).trans (Y.property i j (le_of_not_gt hj)).symm
