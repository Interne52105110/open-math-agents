import OMAStatements.S_mo_181718
import Mathlib

/-!
Square-zero products give the inverse formula and make multiplication of principal units correspond to addition.
-/

open OMA.S_mo_181718 in
theorem OMA.solution : type_of% @OMA.S_mo_181718.main := by
  intro R _ I h
  have inv : ∀ x ∈ I, (1 + x) * (1 - x) = 1 := by
    intro x hx
    linear_combination -h x hx x hx
  let f : Multiplicative I → onePlusSubgroup R I := fun x =>
    ⟨⟨1 + x.toAdd.val, 1 - x.toAdd.val, inv _ x.toAdd.property,
      by rw [mul_comm]; exact inv _ x.toAdd.property⟩, by
        change 1 + x.toAdd.val - 1 ∈ I
        simp⟩
  refine ⟨inv, ⟨{ toFun := f
                  invFun := fun u => Multiplicative.ofAdd ⟨u.val.val - 1, u.property⟩
                  left_inv := ?_
                  right_inv := ?_
                  map_mul' := ?_ }, fun _ => rfl⟩⟩
  · intro x
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change 1 + x.toAdd.val - 1 = x.toAdd.val
    abel
  · intro u
    apply Subtype.ext
    apply Units.ext
    change 1 + (u.val.val - 1) = u.val.val
    abel
  · intro x y
    apply Subtype.ext
    apply Units.ext
    change 1 + (x.toAdd.val + y.toAdd.val) = (1 + x.toAdd.val) * (1 + y.toAdd.val)
    linear_combination -h _ x.toAdd.property _ y.toAdd.property
