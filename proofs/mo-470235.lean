import OMAStatements.S_mo_470235
import Mathlib

/-!
Precomposition preserves multiplication and hence defines a group homomorphism.
Evaluate the operations at the universal projections and identities, then
use naturality to reduce the diagrams to the group laws.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_470235.main := by
  intro C _ _ _ X instG h
  let pre {S T : C} (f : S ⟶ T) : (T ⟶ X) →* (S ⟶ X) :=
    MonoidHom.mk' (fun g => f ≫ g) (h S T f)
  have nat {S T : C} (f : S ⟶ T) (a b : T ⟶ X) :
      f ≫ (a * b) = (f ≫ a) * (f ≫ b) := h S T f a b
  let m : X ⨯ X ⟶ X := prod.fst * prod.snd
  let e : ⊤_ C ⟶ X := 1
  let i : X ⟶ X := (𝟙 X)⁻¹
  have hm (T : C) (a b : T ⟶ X) : prod.lift a b ≫ m = a * b := by
    unfold m
    rw [nat, prod.lift_fst, prod.lift_snd]
  have he (T : C) : terminal.from T ≫ e = 1 := map_one (pre (terminal.from T))
  have hi (T : C) (a : T ⟶ X) : a ≫ i = a⁻¹ := by
    have H : a ≫ i = (a ≫ 𝟙 X)⁻¹ := map_inv (pre a) (𝟙 X)
    rwa [Category.comp_id] at H
  refine ⟨⟨m, e, i⟩, ?_, ?_⟩
  · refine ⟨hm, he, hi, ?_, ?_, ?_, ?_, ?_⟩
    · change prod.map m (𝟙 X) ≫ m = (prod.associator X X X).hom ≫ prod.map (𝟙 X) m ≫ m
      rw [← Category.assoc]
      unfold m
      rw [nat, nat (_ ≫ _)]
      rw [prod.map_fst, prod.map_snd, Category.assoc, Category.assoc, prod.map_fst,
        prod.map_snd, Category.comp_id, Category.comp_id, prod.associator_hom,
        prod.lift_fst, prod.lift_snd_assoc, nat, nat, prod.lift_fst, prod.lift_snd, mul_assoc]
    · change prod.lift (terminal.from X ≫ e) (𝟙 X) ≫ m = 𝟙 X
      rw [hm, he, one_mul]
    · change prod.lift (𝟙 X) (terminal.from X ≫ e) ≫ m = 𝟙 X
      rw [hm, he, mul_one]
    · change prod.lift i (𝟙 X) ≫ m = terminal.from X ≫ e
      rw [hm, he]
      exact inv_mul_cancel _
    · change prod.lift (𝟙 X) i ≫ m = terminal.from X ≫ e
      rw [hm, he]
      exact mul_inv_cancel _
  · rintro ⟨m', e', i'⟩ ⟨hm', he', hi', _⟩
    have a : m' = m := by
      have ha : prod.lift prod.fst prod.snd ≫ m' = m := hm' (X ⨯ X) prod.fst prod.snd
      rwa [prod.lift_fst_snd, Category.id_comp] at ha
    have b : e' = e := by
      have hb : terminal.from (⊤_ C) ≫ e' = e := he' _
      rwa [show terminal.from (⊤_ C) = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp] at hb
    have c : i' = i := by
      have hc : 𝟙 X ≫ i' = i := hi' X (𝟙 X)
      rwa [Category.id_comp] at hc
    exact Prod.ext a (Prod.ext b c)
