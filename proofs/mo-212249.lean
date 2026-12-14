import OMAStatements.S_mo_212249
import Mathlib

/-!
Lift invariant maps through the orbit quotient. For continuity of the inverse, pull back uncurried evaluation along the product of the identity and the open quotient map.
-/

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_212249.main := by
  intro G E X _ _ _ _ _ _
  let Q := MulAction.orbitRel.Quotient G E
  let S := {f : C(E, X) // ∀ (g : G) (e : E), f (g • e) = f e}
  let q : C(E, Q) := ⟨Quotient.mk (MulAction.orbitRel G E), continuous_quot_mk⟩
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  let lift (f : S) : C(Q, X) :=
    ⟨Quotient.lift f.val (by
      intro a b hab
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hab
      exact f.property g b), hq.isQuotientMap.continuous_iff.mpr f.val.continuous⟩
  refine ⟨{ toFun := fun f => ⟨f.comp q, ?_⟩
            invFun := lift
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · intro g e
    exact congrArg f (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩) :
      q (g • e) = q e)
  · intro f
    ext x
    obtain ⟨e, rfl⟩ := hq.surjective x
    rfl
  · intro f
    rfl
  · exact (ContinuousMap.continuous_precomp q).subtype_mk _
  · apply ContinuousMap.continuous_of_continuous_uncurry
    apply (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp
    exact continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
