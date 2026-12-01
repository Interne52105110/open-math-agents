import OMAStatements.S_mo_53456
import Mathlib

/-!
This is Legendre's formula in the form `sub_one_mul_padicValNat_factorial` of Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_53456.main :=
  fun p n hp => @sub_one_mul_padicValNat_factorial p ⟨hp⟩ n
