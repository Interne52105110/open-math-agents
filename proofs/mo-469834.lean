import OMAStatements.S_mo_469834
import Mathlib

/-!
Take F = Unit, B = Bool, b = true and s x = (x on the fiber over true, 0 over false).
Then restriction to the fiber over true undoes s, but every value of leray s vanishes
over false (check on pure tensors, extend by induction), so leray s is not surjective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_469834.main := by
  let s : OMA.S_mo_469834.H Unit →ₗ[ℤ] OMA.S_mo_469834.H (Unit × Bool) :=
    { toFun := fun x p => if p.2 = true then x p.1 else 0
      map_add' := by
        intro x y
        funext p
        by_cases h : p.2 = true <;> simp [h]
      map_smul' := by
        intro c x
        funext p
        by_cases h : p.2 = true <;> simp [h] }
  refine ⟨Unit, Bool, inferInstance, inferInstance, true, s, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    funext f
    rfl
  · intro hb
    have key : ∀ t, OMA.S_mo_469834.leray s t ((), false) = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [OMA.S_mo_469834.leray]
        erw [TensorProduct.lift.tmul]
        show s x ((), false) * y false = 0
        simp [s]
      | add a c ha hc => rw [map_add, Pi.add_apply, ha, hc, add_zero]
    obtain ⟨t, ht⟩ := hb.2 (fun _ => 1)
    have h1 := congrFun ht ((), false)
    rw [key] at h1
    exact zero_ne_one h1
