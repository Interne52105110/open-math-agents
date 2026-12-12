import OMAStatements.S_mo_508583
import Mathlib

/-!
Use join as addition and meet as multiplication. The lattice distributive laws give both ring distributive laws.
-/

theorem OMA.solution : type_of% @OMA.S_mo_508583.main := by
  intro L _ _
  let _ : Zero L := ⟨⊥⟩
  let _ : Add L := ⟨(· ⊔ ·)⟩
  let S : CommSemiring L := {
    add := (· ⊔ ·)
    zero := ⊥
    mul := (· ⊓ ·)
    one := ⊤
    add_assoc := sup_assoc
    add_comm := sup_comm
    zero_add := bot_sup_eq
    add_zero := sup_bot_eq
    mul_assoc := inf_assoc
    mul_comm := inf_comm
    one_mul := top_inf_eq
    mul_one := inf_top_eq
    zero_mul := bot_inf_eq
    mul_zero := inf_bot_eq
    left_distrib := inf_sup_left
    right_distrib := inf_sup_right
    nsmul := nsmulRec }
  exact ⟨S, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, sup_idem, inf_idem⟩
