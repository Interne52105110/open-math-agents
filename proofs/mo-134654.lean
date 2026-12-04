import OMAStatements.S_mo_134654
import Mathlib

/-!
The constant map c : X → pt is a retraction-section partner of the basepoint inclusion:
incl ≫ c = 𝟙, so σ := E(c) is a section of res. Then a ↦ (a - σ (res a), res a) is the splitting.
For X = pt the inclusion is the identity, so res is the identity and its kernel is trivial.
-/

open CategoryTheory in
open OMA.S_mo_134654 in
theorem OMA.solution : type_of% @OMA.S_mo_134654.main := by
  intro E X x
  obtain ⟨c, hc⟩ : ∃ c : X ⟶ pt, incl X x ≫ c = 𝟙 _ :=
    ⟨TopCat.ofHom (ContinuousMap.const X PUnit.unit), by ext y⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : E.obj (.op pt) →+ E.obj (.op X), ∀ b, res E X x (σ b) = b := by
    refine ⟨(E.map c.op).hom, fun b => ?_⟩
    have h1 : E.map c.op ≫ E.map (incl X x).op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, hc, op_id,
        CategoryTheory.Functor.map_id]
    exact congrArg (fun f => f.hom b) h1
  have hm : ∀ a, a - σ (res E X x a) ∈ (res E X x).ker := fun a =>
    (AddMonoidHom.mem_ker).2 (by rw [map_sub, hσ, sub_self])
  refine ⟨⟨{
      toFun := fun a => (⟨a - σ (res E X x a), hm a⟩, res E X x a)
      invFun := fun p => (p.1 : E.obj (.op X)) + σ p.2
      left_inv := fun a => sub_add_cancel _ _
      right_inv := fun p => ?_
      map_add' := fun a b => ?_ }, fun _ => rfl⟩, ?_⟩
  · obtain ⟨⟨k, hk⟩, b⟩ := p
    rw [AddMonoidHom.mem_ker] at hk
    have hr : res E X x (k + σ b) = b := by rw [map_add, hk, hσ, zero_add]
    refine Prod.ext (Subtype.ext ?_) hr
    show k + σ b - σ (res E X x (k + σ b)) = k
    rw [hr, add_sub_cancel_right]
  · refine Prod.ext (Subtype.ext ?_) ?_
    · show a + b - σ (res E X x (a + b)) = a - σ (res E X x a) + (b - σ (res E X x b))
      rw [map_add, map_add]
      abel
    · show res E X x (a + b) = res E X x a + res E X x b
      exact map_add _ _ _
  · have hid : ∀ a, res E pt PUnit.unit a = a := by
      intro a
      have h : incl pt PUnit.unit = 𝟙 _ := by ext y
      show (E.map (incl pt PUnit.unit).op).hom a = a
      rw [h, op_id, CategoryTheory.Functor.map_id]
      rfl
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha := a.2
    have hb := b.2
    rw [AddMonoidHom.mem_ker, hid] at ha hb
    rw [ha, hb]
