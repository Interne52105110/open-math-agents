import OMAStatements.S_mo_418360
import Mathlib

/-!
Sum the diagonal identities and substitute the entries of the Jacobi matrix.
-/

open OMA.S_mo_418360 in
theorem OMA.solution : type_of% @OMA.S_mo_418360.main := by
  intro n R x D B₂ B₄ h₂ h₄ q
  have hs : sharp R R x = 9 * (B₂ * B₂).trace := by
    simp only [sharp, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show jacobi R x i j = -(3 * B₂ i j) by linarith [h₂ i j],
        show jacobi R x j i = -(3 * B₂ j i) by linarith [h₂ j i]]
    ring
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h₄ i i)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_div] at ht
  rw [hs]
  simp only [Matrix.trace, Matrix.diag_apply]
  constructor <;> intro h <;> linarith
