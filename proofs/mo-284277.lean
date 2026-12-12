import OMAStatements.S_mo_284277
import Mathlib

/-!
Unit scalars preserve norms and orthogonality. One nonzero vector detects the scalar.
A singleton frame is determined by its sole unit vector.
-/

open OMA.S_mo_284277 in
theorem OMA.solution : type_of% @OMA.S_mo_284277.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n r u v
    constructor
    · intro i
      rw [norm_smul, Circle.norm_coe, one_mul, v.2.1 i]
    · intro i j hij
      rw [inner_smul_left, inner_smul_right, v.2.2 hij, mul_zero, mul_zero]
  · intro n r hr u v h
    let i : Fin r := ⟨0, hr⟩
    apply Subtype.ext
    change (u : ℂ) = 1
    apply smul_left_injective ℂ (v.2.ne_zero i)
    change (u : ℂ) • v.1 i = (1 : ℂ) • v.1 i
    rw [one_smul]
    exact congrFun h i
  · intro n
    refine ⟨{ toFun := fun v => ⟨v.1 0, by simpa using v.2.1 0⟩
              invFun := fun w => ⟨fun _ => w.1, fun _ => by simp,
                fun i j h => (h (Subsingleton.elim i j)).elim⟩
              left_inv := fun v => Subtype.ext (funext fun i =>
                congrArg v.1 (Subsingleton.elim 0 i))
              right_inv := fun _ => rfl }, fun _ _ => rfl⟩
