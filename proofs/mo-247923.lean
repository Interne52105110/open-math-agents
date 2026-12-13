import OMAStatements.S_mo_247923
import Mathlib

/-!
Expand in the two summands. Idempotence combines the quadratic term with the linear terms, and orthogonality kills cross terms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_247923.main := by
  intro A _ _ _ _
  constructor
  · intro p hp hs
    let f : ℂ → A := fun z => 1 + (z - 1) • p
    have hm (z w : ℂ) : f (z*w) = f z * f w := by
      unfold f
      rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, hp,
        smul_smul, add_assoc, ← add_smul, ← add_smul]
      congr 2
      ring
    refine ⟨by simp, hm, ?_⟩
    intro z hz
    have e : star (f z) = f (star z) := by simp [f, hs]
    change star (f z) * f z = 1 ∧ f z * star (f z) = 1
    rw [e, ← hm, ← hm, mul_comm z, hz]
    simp [f]
  · intro p q _ _ hpq _ z
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, hpq]
    simp [smul_add, add_comm, add_left_comm]
