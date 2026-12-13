import OMAStatements.S_mo_279253
import Mathlib

/-!
Average over the finite group. Left translation permutes the terms,
and invariant factors can be pulled through the sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  intro k R G _ _ _ _ _ _ _ h
  let c := (Fintype.card G : k)⁻¹
  refine ⟨fun x => c • ∑ g : G, g • x, ?_, ?_, ?_, ?_⟩
  · intro x g
    rw [smul_comm g c, Finset.smul_sum]
    simp only [smul_smul]
    exact congrArg (fun y : R => c • y) (Equiv.sum_comp (Equiv.mulLeft g) (fun a : G => a • x))
  · intro a ha
    simp only [ha, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ h, one_smul]
  · intro x y
    simp only [smul_add, Finset.sum_add_distrib]
  · intro a x ha
    simp only [smul_mul', ha, ← Finset.mul_sum, mul_smul_comm]
