import OMAStatements.S_mo_219450
import Mathlib

/-!
Transpose twice and project onto the two eigenspaces. Their intersection vanishes since two is invertible.
-/

open OMA.S_mo_219450 in
theorem OMA.solution : type_of% @OMA.S_mo_219450.main := by
  intro R _ _ F _ _
  let T := transposeMap R F
  have inv (u : F →ₗ[R] F →ₗ[R] R) : T (T u) = u := rfl
  have half (u : F →ₗ[R] F →ₗ[R] R) : ⅟(2 : R) • (u + u) = u := by
    rw [← two_smul R, ← mul_smul, invOf_mul_self, one_smul]
  have dec (u : F →ₗ[R] F →ₗ[R] R) :
      ⅟(2 : R) • (u + T u) ∈ symSubmodule R F ∧
      ⅟(2 : R) • (u - T u) ∈ skewSubmodule R F ∧
      ⅟(2 : R) • (u + T u) + ⅟(2 : R) • (u - T u) = u := by
    refine ⟨?_, ?_, ?_⟩
    · change T (⅟(2 : R) • (u + T u)) = ⅟(2 : R) • (u + T u)
      rw [map_smul, map_add, inv, add_comm]
    · change T (⅟(2 : R) • (u - T u)) = -(⅟(2 : R) • (u - T u))
      ext x y
      simp [T, transposeMap, sub_eq_add_neg, add_comm]
      ring
    · rw [← smul_add, show u + T u + (u - T u) = u + u by abel, half]
  refine ⟨rfl, ⟨?_, ?_⟩, dec⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro u hu
    have e : u = -u := (show T u = u from hu.1).symm.trans hu.2
    have z : u + u = 0 := by
      calc
        u + u = u + -u := congrArg (u + ·) e
        _ = 0 := add_neg_cancel u
    rw [Submodule.mem_bot, ← half u, z, smul_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro u _
    exact Submodule.mem_sup.mpr ⟨_, (dec u).1, _, (dec u).2.1, (dec u).2.2⟩
