import OMAStatements.S_mo_218732
import Mathlib

/-!
Base change the chosen coordinates and distribute tensor product over
the finite product. Transport scalars through this frame. The top exterior
power of the dual then has a basis indexed by a singleton.
-/

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_218732.main := by
  intro R T _ _ _ _ I n c J
  let B := T ⊗[R] (R ⧸ I)
  let u := I.tensorCotangentEquiv R T
  let e : J.Cotangent ≃ₗ[T] (Fin n → B) :=
    u.symm.trans (((c.restrictScalars R).baseChange R T I.Cotangent (Fin n → R ⧸ I)).trans
      (TensorProduct.piRight R T T (fun _ : Fin n => R ⧸ I)))
  refine ⟨e, ?_, ?_⟩
  · intro t x i
    change e (u (t ⊗ₜ[R] x)) i = _
    unfold e
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  · let _ := e.toAddEquiv.module B
    let l : J.Cotangent ≃ₗ[B] (Fin n → B) := e.toAddEquiv.linearEquiv B
    have hl (b : B) (x : J.Cotangent) : e (b • x) = b • e x := l.map_smul b x
    constructor
    · constructor
      intro t b x
      apply e.injective
      rw [hl, map_smul, hl, smul_assoc]
    · let d := Module.Basis.exteriorPower (R := B) (M := Module.Dual B J.Cotangent)
        (I := Fin n) n (Module.Basis.ofEquivFun l).dualBasis
      refine ⟨d.equiv (Module.Basis.singleton Unit B) (Fintype.equivOfCardEq ?_)⟩
      rw [Fintype.card_eq_nat_card, Set.powersetCard.card]
      simp
