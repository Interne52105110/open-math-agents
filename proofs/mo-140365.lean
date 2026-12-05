import OMAStatements.S_mo_140365
import Mathlib

/-!
Part 1: the comonoid laws are exactly the coalgebra axioms; an algebra with algebra-hom comultiplication
and counit satisfying them is a bialgebra by `Bialgebra.mk'`, and conversely.
Part 2: a Hopf algebra gives the anti-algebra hom `HopfAlgebra.antipodeAlgHomOp`; conversely the
inverse laws for the linear map underlying `s` are exactly the antipode axioms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140365.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ alg d e
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := h
      let C : Coalgebra K A :=
        { comul := d.toLinearMap
          counit := e.toLinearMap
          coassoc := h1
          rTensor_counit_comp_comul := h2
          lTensor_counit_comp_comul := h3 }
      refine ⟨Bialgebra.mk' K A (C := C) (map_one e) (fun {a b} => map_mul e a b) (map_one d)
        (fun {a b} => map_mul d a b), rfl, HEq.rfl, HEq.rfl⟩
    · rintro ⟨b, hb, hc, he⟩
      subst hb
      have hc' := eq_of_heq hc
      have he' := eq_of_heq he
      dsimp only [OMA.S_mo_140365.ComonoidLaws]
      rw [← hc', ← he']
      exact ⟨Coalgebra.coassoc, Coalgebra.rTensor_counit_comp_comul,
        Coalgebra.lTensor_counit_comp_comul⟩
  · intro K A _ _ b
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨HopfAlgebra.antipodeAlgHomOp K A, ?_⟩
      have hS : (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.toLinearMap ∘ₗ
          (HopfAlgebra.antipodeAlgHomOp K A).toLinearMap = HopfAlgebra.antipode K := by
        ext x
        rfl
      rw [hS]
      intro a
      exact ⟨HopfAlgebra.mul_antipode_rTensor_comul_apply a,
        HopfAlgebra.mul_antipode_lTensor_comul_apply a⟩
    · rintro ⟨s, hs⟩
      refine ⟨{ toBialgebra := b
                antipode := (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.toLinearMap ∘ₗ
                  s.toLinearMap
                mul_antipode_rTensor_comul := LinearMap.ext fun a => (hs a).1
                mul_antipode_lTensor_comul := LinearMap.ext fun a => (hs a).2 }, rfl⟩
