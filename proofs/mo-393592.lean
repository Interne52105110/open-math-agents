import OMAStatements.S_mo_393592
import Mathlib

/-!
For propositions, a closure package gives the function by applying the code to the environment,
and a function is packaged with the trivial environment. For types, evaluation respects the
generating relation, so it descends to the quotient. Every package is related to the unit package
of its evaluation through the map from the one-point environment that picks the stored
environment value, so evaluation and the unit package are inverse to each other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_393592.main := by
  refine ⟨fun A B => ⟨fun ⟨_, e, f⟩ => f e, fun f => ⟨True, trivial, fun _ => f⟩⟩, fun A B => ?_⟩
  have hresp : ∀ p q : OMA.S_mo_393592.Pack A B,
      Relation.EqvGen OMA.S_mo_393592.packRel p q →
      OMA.S_mo_393592.packEval p = OMA.S_mo_393592.packEval q := by
    intro p q h
    induction h with
    | rel x y hxy =>
      obtain ⟨g, hg1, hg2⟩ := hxy
      funext a
      show x.2.2 x.2.1 a = y.2.2 y.2.1 a
      rw [hg2, hg1]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨⟨Quotient.lift OMA.S_mo_393592.packEval hresp,
    fun f => Quotient.mk (OMA.S_mo_393592.packSetoid A B) (OMA.S_mo_393592.unitPack f), ?_, ?_⟩,
    fun p => rfl, fun f => rfl⟩
  · intro x
    refine Quotient.inductionOn x fun p => ?_
    show Quotient.mk (OMA.S_mo_393592.packSetoid A B)
        (OMA.S_mo_393592.unitPack (OMA.S_mo_393592.packEval p)) =
      Quotient.mk (OMA.S_mo_393592.packSetoid A B) p
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨fun _ => p.2.1, rfl, fun _ _ => rfl⟩)
  · intro f
    rfl
