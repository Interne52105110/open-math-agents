import OMAStatements.S_mo_282155
import Mathlib

/-!
Transpose the double sum to cancel the two Hessian terms. Integrate the
periodic derivative in the loop variable, then integrate the action derivative.
-/

open OMA.S_mo_282155 in
theorem OMA.solution : type_of% @OMA.S_mo_282155.main := by
  constructor
  · intro n df a b H s t q p v w hH hd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [fiberFlow]
    · simp only [fiberFlow, add_smul, Prod.mk.injEq, true_and]
      abel
    · simp [fiberFlow, ← hd]
    · have h :
          (∑ i, v.1 i * (t * ∑ j, H i j * w.1 j)) =
          ∑ i, (t * ∑ j, H i j * v.1 j) * w.1 i := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hH j i]
        ring
      simp only [sympForm, fiberFlowDeriv, mul_add, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, h]
      ring
    · simp [sympForm, Finset.sum_neg_distrib]
  · intro A D F E ha hd he hf hc hp
    apply sub_eq_zero.mp
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt ha hd.intervalIntegrable]
    have hz (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : D t = 0 := by
      rw [he t ht, intervalIntegral.integral_eq_sub_of_hasDerivAt (hf t ht)
        (hc t ht).intervalIntegrable, hp t ht, sub_self]
    calc
      _ = ∫ _s in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr hz
      _ = 0 := by simp
