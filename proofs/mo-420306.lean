import OMAStatements.S_mo_420306
import Mathlib

/-!
The retraction sends `x` to `e⁻¹ ((e x).1, origin)`, which lies in the central fibre and is the
identity on it.  So the inclusion `i` of the fibre satisfies `r ∘ i = id`; applying the
contravariant functor `H` gives `H(i) ∘ H(r) = id`, hence `H(r)` is injective.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_420306.main := by
  intro X Y _ _ f e he
  let r : C(X, {x : X // f x = OMA.S_mo_420306.origin}) :=
    ⟨fun x => ⟨e.symm ((e x).1, OMA.S_mo_420306.origin),
      by rw [← he, Homeomorph.apply_symm_apply]⟩,
      Continuous.subtype_mk (e.symm.continuous.comp
        ((continuous_fst.comp e.continuous).prodMk continuous_const))
        (fun x => by
          show f (e.symm ((e x).1, OMA.S_mo_420306.origin)) = OMA.S_mo_420306.origin
          rw [← he, Homeomorph.apply_symm_apply])⟩
  have hr : ∀ x : {x : X // f x = OMA.S_mo_420306.origin}, r x.val = x := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    show e.symm ((e x).1, OMA.S_mo_420306.origin) = x
    have h : (e x).2 = OMA.S_mo_420306.origin := (he _).trans hx
    rw [← h, Prod.mk.eta, Homeomorph.symm_apply_apply]
  refine ⟨r, hr, ?_⟩
  intro H a b hab
  let i : C({x : X // f x = OMA.S_mo_420306.origin}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : TopCat.ofHom i ≫ TopCat.ofHom r =
      𝟙 (TopCat.of {x : X // f x = OMA.S_mo_420306.origin}) := by
    ext x
    exact congrArg Subtype.val (hr x)
  have hc : (TopCat.ofHom r).op ≫ (TopCat.ofHom i).op = 𝟙 _ := by
    rw [← op_comp, hcomp, op_id]
  have key : ∀ z, H.map (TopCat.ofHom i).op (H.map (TopCat.ofHom r).op z) = z := fun z => by
    rw [← Functor.map_comp_apply, hc, Functor.map_id_apply]
  exact (key a).symm.trans ((congrArg (H.map (TopCat.ofHom i).op) hab).trans (key b))
