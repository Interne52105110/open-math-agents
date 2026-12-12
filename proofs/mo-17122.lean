import OMAStatements.S_mo_17122
import Mathlib

/-!
Contract the first tensor factor using the given retraction.
In degree one this gives the identity minus the preceding coboundary
composed with contraction.
-/

open OMA.S_mo_17122 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_17122.main := by
  intro A B _ _ _ s hs
  let c : B ⊗[A] B →ₗ[A] B := (TensorProduct.lid A B).toLinearMap.comp (s.rTensor B)
  have ct (x y : B) : c (x ⊗ₜ[A] y) = s x • y := by
    simp [c]
  have f (x : B) : d0 A B x = (1 : B) ⊗ₜ[A] x - x ⊗ₜ[A] (1 : B) := rfl
  have g (x y : B) : d1 A B (x ⊗ₜ[A] y) =
      ((1 : B) ⊗ₜ[A] x) ⊗ₜ[A] y - (x ⊗ₜ[A] (1 : B)) ⊗ₜ[A] y +
      (x ⊗ₜ[A] y) ⊗ₜ[A] (1 : B) := rfl
  have retract (a : A) : s (Algebra.linearMap A B a) = a := by
    change s (algebraMap A B a) = a
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hs, smul_eq_mul, mul_one]
  refine ⟨Function.LeftInverse.injective (g := s) retract, ?_, ?_⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      rw [f] at h
      have e := congrArg c (sub_eq_zero.mp h)
      rw [ct, ct, hs, one_smul, ← Algebra.algebraMap_eq_smul_one] at e
      exact ⟨s x, e.symm⟩
    · rintro ⟨a, rfl⟩
      rw [f, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]
  · have contract (t : B ⊗[A] B) : c.rTensor B (d1 A B t) = t - d0 A B (c t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy, map_add, map_add]
        abel
      | tmul x y =>
        rw [g, map_add, map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.rTensor_tmul, ct, ct, ct, hs, one_smul, f,
          TensorProduct.smul_tmul]
        abel
    ext t
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      have e := contract t
      rw [h, map_zero] at e
      exact ⟨c t, (sub_eq_zero.mp e.symm).symm⟩
    · rintro ⟨x, rfl⟩
      rw [f, map_sub, g, g]
      abel
