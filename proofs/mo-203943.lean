import OMAStatements.S_mo_203943
import Mathlib

/-!
Apply naturality to evaluation at a vector from the free module of rank one.
Linearity on the regular module then forces the scalar to be central.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203943.main := by
  intro R _
  constructor
  · intro η h
    have e (M : Type) [AddCommGroup M] [Module R M] (m : M) : η M m = η R 1 • m := by
      let f : R →ₗ[R] M := {
        toFun := fun r => r • m
        map_add' := fun a b => add_smul a b m
        map_smul' := fun a b => mul_smul a b m }
      have he := h R M f 1
      change η M ((1 : R) • m) = η R 1 • m at he
      rwa [one_smul] at he
    refine ⟨Subring.mem_center_iff.mpr ?_, e⟩
    intro r
    have he := e R r
    rw [← mul_one r, ← smul_eq_mul, map_smul, smul_eq_mul] at he
    change r * η R 1 = η R 1 * (r * 1) at he
    rw [mul_one] at he
    exact he
  · intro z hz
    have hc := Subring.mem_center_iff.mp hz
    let η (M : Type) [AddCommGroup M] [Module R M] : M →ₗ[R] M := {
      toFun := fun m => z • m
      map_add' := fun a b => smul_add z a b
      map_smul' := fun r m => by
        change z • r • m = r • z • m
        rw [← mul_smul, ← mul_smul, hc r] }
    refine ⟨η, ?_, mul_one z⟩
    intro M N _ _ _ _ f m
    exact (map_smul f z m).symm
