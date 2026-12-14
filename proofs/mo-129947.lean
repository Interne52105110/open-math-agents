import OMAStatements.S_mo_129947
import Mathlib

/-!
Test equality with the identity entrywise. An integer reduces to zero exactly when it is divisible by the modulus.
-/

theorem OMA.solution : type_of% @OMA.S_mo_129947.main := by
  intro N
  refine ⟨?_, inferInstance⟩
  apply Set.ext
  intro A
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Matrix.SpecialLinearGroup.ext_iff]
  change (∀ i j, ((A i j : ℤ) : ZMod N) = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) ↔
    ∀ i j, (N : ℤ) ∣ A i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
