import OMAStatements.S_mo_198958
import Mathlib

/-!
Insert the middle unit with the right inclusion and multiply adjacent factors using associativity.
-/

open OMA.S_mo_198958 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_198958.main := by
  intro A B _ _ _
  let ε : B ⊗[A] B →ₐ[A] B := Algebra.TensorProduct.lmul' A
  let i := AlgHom.id A B
  let Δ : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
    Algebra.TensorProduct.map i Algebra.TensorProduct.includeRight
  let L := (Algebra.TensorProduct.map ε i).comp
    (Algebra.TensorProduct.assoc A A A B B B).symm.toAlgHom
  let R := Algebra.TensorProduct.map i ε
  refine ⟨ε, Δ, L, R, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · apply Algebra.TensorProduct.ext'
    intro a b
    change (a * 1) ⊗ₜ[A] b = a ⊗ₜ[A] b
    rw [mul_one]
  · apply Algebra.TensorProduct.ext'
    intro a b
    change a ⊗ₜ[A] (1 * b) = a ⊗ₜ[A] b
    rw [one_mul]
  · intro b
    rw [map_sub]
    change b * 1 - 1 * b = 0
    rw [mul_one, one_mul, sub_self]
