import OMAStatements.S_mo_136347
import Mathlib

/-!
Interpret every vertex as Bool. The resulting product-preserving functor F has
F (i X) ≃ Bool for every X; an isomorphism i (A ⨯ B) ≅ i A ⨯ i B would then give
Bool ≃ F (i A ⨯ i B) ≃ F (i A) × F (i B) ≃ Bool × Bool, impossible by cardinality.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_136347.main := by
  intro C _ _ D _ _ i hyp A B ⟨e⟩
  obtain ⟨F, hF, hEq⟩ := hyp { obj := fun _ => Bool, map := fun _ => 𝟙 Bool }
  obtain ⟨eAB⟩ := hEq (A ⨯ B)
  obtain ⟨eA⟩ := hEq A
  obtain ⟨eB⟩ := hEq B
  have φ : Bool ≃ Bool × Bool :=
    eAB.symm.trans ((F.mapIso e).toEquiv.trans ((PreservesLimitPair.iso F _ _).toEquiv.trans
      ((Types.binaryProductIso _ _).toEquiv.trans (Equiv.prodCongr eA eB))))
  have h := Fintype.card_congr φ
  simp at h
