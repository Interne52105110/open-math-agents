import OMAStatements.S_mo_268347
import Mathlib

/-!
Continuity passes from the cyclotomic character to diagonal matrices.
The inverse twist cancels each power, and fifth powers fix the residue field.
-/

open OMA.S_mo_268347 in
theorem OMA.solution : type_of% @OMA.S_mo_268347.main := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : Continuous chi := cyclotomicCharacter.continuous 5 ℚ (AlgebraicClosure ℚ)
  refine ⟨hc, ?_, ?_, ?_, isConnected_singleton⟩
  · intro n
    refine ⟨by simp [rho], ?_, ?_, ?_⟩
    · intro g h
      simp [rho, mul_pow]
    · have h : Continuous (fun g : G => fun _ : Fin 4 => (chi g).val ^ n) :=
        continuous_pi fun _ => (Units.continuous_val.comp hc).pow n
      exact h.matrix_diagonal
    · have eq (g : G) : normalized n g = 1 := by
        unfold normalized rho
        rw [← map_mul, ← mul_pow, Units.inv_mul, one_pow, map_one]
      simp [funext eq]
  · intro g
    constructor
    · intro h
      have e := congrArg (fun m : M (ZMod 5) => m 0 0) h
      simpa [rhoMod] using e
    · intro h
      simp [rhoMod, h]
  · intro g
    have e : ∀ a : ZMod 5, a ^ 5 = a := by decide
    simp [rhoMod, e]
