import OMAStatements.S_mo_474480
import Mathlib

/-!
Project each open set to the orbit space. The homotopy descends because
it respects orbits and the product with the restricted projection is an open quotient.
-/

open OMA.S_mo_474480 in
theorem OMA.solution : type_of% @OMA.S_mo_474480.main := by
  intro G _ X _ _ _
  let Y := MulAction.orbitRel.Quotient G X
  let q : X → Y := Quotient.mk (MulAction.orbitRel G X)
  have qo : IsOpenMap q := isOpenMap_quotient_mk'_mul
  have qc : Continuous q := continuous_quot_mk
  have proj (g : G) (x : X) : q (g • x) = q x := Quotient.sound ⟨g,rfl⟩
  apply le_sInf
  rintro k ⟨n,U,rfl,hU,cover⟩
  apply sInf_le
  refine ⟨n, fun i => q '' U i, rfl, ?_, ?_⟩
  · intro i
    obtain ⟨ho,inv,x₀,H,hc,he,h0,h1⟩ := hU i
    let V := q '' U i
    let p : U i → V := fun x => ⟨q x, x, x.property, rfl⟩
    have sur : Function.Surjective p := by
      rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    have hp : IsOpenQuotientMap p := by
      refine ⟨sur, (qc.comp continuous_subtype_val).subtype_mk _, ?_⟩
      intro s hs
      have eq : p '' s = Subtype.val ⁻¹' (q '' (Subtype.val '' s)) := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x, ⟨x,hx,rfl⟩,rfl⟩
        · rintro ⟨_,⟨x,hx,rfl⟩,e⟩
          exact ⟨x,hx,Subtype.ext e⟩
      rw [eq]
      exact (qo _ (ho.isOpenMap_subtype_val _ hs)).preimage continuous_subtype_val
    choose r hr using sur
    let F : unitInterval × V → Y := fun z => q (H (z.1,r z.2))
    have eq (t : unitInterval) (x : U i) : F (t,p x) = q (H (t,x)) := by
      have e : q (r (p x)) = q x := congrArg Subtype.val (hr (p x))
      obtain ⟨g,hg⟩ := (show ∃ g : G, g • x.val = (r (p x)).val from Quotient.exact e)
      have er : r (p x) = ⟨g • x.val, inv g _ x.property⟩ := Subtype.ext hg.symm
      change q (H (t,r (p x))) = _
      rw [er, he, proj]
    refine ⟨qo _ ho,q x₀,F,?_,?_,?_⟩
    · apply (IsOpenQuotientMap.id.prodMap hp).continuous_comp_iff.mp
      have ef : F ∘ Prod.map (id : unitInterval → unitInterval) p = q ∘ H :=
        funext fun z => eq z.1 z.2
      rw [ef]
      exact qc.comp hc
    · intro y
      obtain ⟨x,rfl⟩ := hp.surjective y
      rw [eq,h0]
    · intro y
      obtain ⟨x,rfl⟩ := hp.surjective y
      obtain ⟨g,hg⟩ := h1 x
      rw [eq,hg,proj]
  · rw [← Set.image_iUnion,cover,Set.image_univ]
    exact Set.range_eq_univ.mpr (Quotient.mk_surjective)
