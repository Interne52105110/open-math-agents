import OMAStatements.S_mo_479371
import Mathlib

/-!
Move ideal factors across the tensor sign to kill them in the quotient, then induct on products.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_479371.main := by
  intro R P _ _ _ I
  have kill (a : P) (ha : a ∈ I) (x : KaehlerDifferential R P) :
      (a • x) ⊗ₜ[P] (1 : P ⧸ I) = 0 := by
    rw [TensorProduct.smul_tmul]
    have e : a • (1 : P ⧸ I) = 0 := by
      change Ideal.Quotient.mk I a * 1 = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    rw [e, TensorProduct.tmul_zero]
  have lin (p a : P) (ha : a ∈ I) :
      KaehlerDifferential.D R P (p * a) ⊗ₜ[P] (1 : P ⧸ I) =
        p • (KaehlerDifferential.D R P a ⊗ₜ[P] (1 : P ⧸ I)) := by
    rw [Derivation.leibniz, TensorProduct.add_tmul, kill a ha, add_zero, TensorProduct.smul_tmul']
  refine ⟨?_, lin⟩
  intro x hx
  rw [pow_two] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro p hp a ha
    rw [smul_eq_mul, lin p a ha, TensorProduct.smul_tmul', kill p hp]
  · intro a b ha hb
    rw [map_add, TensorProduct.add_tmul, ha, hb, zero_add]
