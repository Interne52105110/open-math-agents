import OMAStatements.S_mo_265408
import Mathlib

/-!
Evaluate each axiom at a coordinate and apply the corresponding axiom of L.
-/

open OMA.S_mo_265408 in
theorem OMA.solution : type_of% @OMA.S_mo_265408.main := by
  intro R A I _ _ _ L
  refine ⟨{
    bracket := fun X Y t => L.bracket (X t) (Y t)
    anchor := fun X f t => L.anchor (X t) (f t)
    bracket_add_left := fun x y z => funext fun t => L.bracket_add_left (x t) (y t) (z t)
    bracket_add_right := fun x y z => funext fun t => L.bracket_add_right (x t) (y t) (z t)
    bracket_self := fun x => funext fun t => L.bracket_self (x t)
    jacobi := fun x y z => funext fun t => L.jacobi (x t) (y t) (z t)
    anchor_add_left := fun x y z => funext fun t => L.anchor_add_left (x t) (y t) (z t)
    anchor_smul_left := fun x y z => funext fun t => L.anchor_smul_left (x t) (y t) (z t)
    anchor_add_right := fun x y z => funext fun t => L.anchor_add_right (x t) (y t) (z t)
    anchor_mul_right := fun x y z => funext fun t => L.anchor_mul_right (x t) (y t) (z t)
    leibniz := fun x y z => funext fun t => L.leibniz (x t) (y t) (z t)
    anchor_bracket := fun x y z => funext fun t => L.anchor_bracket (x t) (y t) (z t)
  }, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
