import OMAStatements.S_mo_294217
import Mathlib

/-!
The comparison map sends a fixed compatible sequence to the sequence of its terms, each viewed in
the fixed subgroup; the inverse forgets these memberships. All fields are bookkeeping.
-/

theorem OMA.solution : type_of% @OMA.S_mo_294217.main := by
  intro G _ A _ f ρ h
  exact ⟨{ toFun := fun x => ⟨fun n => ⟨x.val.val n, fun g => congrFun (x.property g) n⟩,
              fun n => Subtype.ext (x.val.property n)⟩
           invFun := fun y => ⟨⟨fun n => (y.val n).val, fun n => congrArg Subtype.val (y.property n)⟩,
              fun g => funext fun n => (y.val n).property g⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl }, fun _ _ => rfl⟩
