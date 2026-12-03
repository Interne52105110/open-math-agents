import OMAStatements.S_mo_508534
import Mathlib

/-!
The pullback-pushout operation is the addition of the group `Ext M N 1`. The external direct sum
is `fst ≫ x ≫ inl + snd ≫ y ≫ inr`; composing with the diagonal on the left and with the
codiagonal on the right, bilinearity of composition and the biproduct identities give `x + y`.
Associativity is then associativity of addition.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian in
theorem OMA.solution : type_of% @OMA.S_mo_508534.main := by
  intro R _ M N x y z
  have key : ∀ a b : Ext M N 1, OMA.S_mo_508534.baerSum a b = a + b := by
    intro a b
    unfold OMA.S_mo_508534.baerSum OMA.S_mo_508534.extDirectSum
    rw [Ext.biprodAddEquiv_symm_apply]
    dsimp only
    rw [Ext.comp_add, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, biprod.lift_fst,
      biprod.lift_snd, Ext.mk₀_id_comp, Ext.mk₀_id_comp, Ext.add_comp,
      Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, biprod.inl_desc, biprod.inr_desc,
      Ext.comp_mk₀_id, Ext.comp_mk₀_id]
  rw [key, key, key, key, add_assoc]
