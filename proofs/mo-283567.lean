import OMAStatements.S_mo_283567
import Mathlib

/-!
Glue a family to the identity on the closed complement of the interior. Apply this to each homeomorphism, its inverse and the homotopy.
-/

open Set OMA.S_mo_283567 in
theorem OMA.solution : type_of% @OMA.S_mo_283567.main := by
  classical
  intro X _ S hs
  let extend (f : S → S) (x : X) : X := if h : x ∈ S then (f ⟨x, h⟩).val else x
  have inside (f : S → S) (x : X) (h : x ∈ S) : extend f x = (f ⟨x, h⟩).val :=
    dif_pos h
  have outside (f : S → S) (x : X) (h : x ∉ S) : extend f x = x := dif_neg h
  have glue (H : unitInterval × S → S) (hc : Continuous H)
      (hb : ∀ t (x : S), x.val ∈ frontier S → H (t, x) = x) :
      Continuous (fun p : unitInterval × X => extend (fun x => H (p.1, x)) p.2) := by
    let A : Set (unitInterval × X) := Prod.snd ⁻¹' S
    let B : Set (unitInterval × X) := Prod.snd ⁻¹' (interior S)ᶜ
    have cover : A ∪ B = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases hp : p.2 ∈ interior S
      · exact Or.inl (show p.2 ∈ S from interior_subset hp)
      · exact Or.inr hp
    rw [← continuousOn_univ, ← cover]
    apply ContinuousOn.union_of_isClosed _ _ (hs.preimage continuous_snd)
      (isOpen_interior.isClosed_compl.preimage continuous_snd)
    · apply continuousOn_iff_continuous_domRestrict.mpr
      let F : A → unitInterval × S := fun p => (p.val.1, ⟨p.val.2, p.property⟩)
      have cf : Continuous F := continuous_subtype_val.fst.prodMk
        (continuous_subtype_val.snd.subtype_mk _)
      apply (continuous_subtype_val.comp (hc.comp cf)).congr
      intro p
      exact (inside (fun x => H (p.val.1, x)) p.val.2 p.property).symm
    · apply continuous_snd.continuousOn.congr
      intro p hp
      change extend (fun x => H (p.1, x)) p.2 = p.2
      by_cases h : p.2 ∈ S
      · exact (inside (fun x => H (p.1, x)) p.2 h).trans
          (congrArg Subtype.val (hb p.1 ⟨p.2,h⟩ ⟨subset_closure h, hp⟩))
      · exact outside (fun x => H (p.1, x)) p.2 h
  have cont (f : S ≃ₜ S) (hf : ∀ x : S, x.val ∈ frontier S → f x = x) :
      Continuous (extend f) :=
    (glue (fun p => f p.2) (f.continuous.comp continuous_snd) (fun _ => hf)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : X => ((0 : unitInterval), x)))
  have inv (f : S ≃ₜ S) : Function.LeftInverse (extend f.symm) (extend f) := by
    intro x
    by_cases h : x ∈ S
    · rw [inside _ _ h, inside _ _ (f ⟨x,h⟩).property]
      exact congrArg Subtype.val (f.symm_apply_apply ⟨x,h⟩)
    · rw [outside _ _ h, outside _ _ h]
  let E (f : HomeoRelBoundary S) : X ≃ₜ X :=
    { toFun := extend f.val
      invFun := extend f.val.symm
      left_inv := inv f.val
      right_inv := inv f.val.symm
      continuous_toFun := cont f.val f.property
      continuous_invFun := cont f.val.symm (fun x hx =>
        f.val.symm_apply_eq.mpr (f.property x hx).symm) }
  refine ⟨E, fun f => inside f.val, fun f => outside f.val, ?_, ?_, ?_⟩
  · apply Homeomorph.ext
    intro x
    change extend (Homeomorph.refl S) x = x
    by_cases h : x ∈ S
    · exact inside _ _ h
    · exact outside _ _ h
  · intro f g
    apply Homeomorph.ext
    intro x
    change extend (f.val.trans g.val) x = extend g.val (extend f.val x)
    by_cases h : x ∈ S
    · rw [inside _ _ h, inside _ _ h, inside _ _ (f.val ⟨x,h⟩).property]
      rfl
    · rw [outside _ _ h, outside _ _ h, outside _ _ h]
  · rintro f g ⟨H, hc, h₀, h₁, hb⟩
    refine ⟨_, glue H hc hb, ?_, ?_⟩
    · intro x
      exact congrArg (fun k : S → S => extend k x) (funext h₀)
    · intro x
      exact congrArg (fun k : S → S => extend k x) (funext h₁)