import OMAStatements.S_mo_487643
import Mathlib

/-!
Represent field elements by left multiplication in a basis of size two, then restrict to units.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487643.main := by
  intro p _
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Nat.card_units, GaloisField.card p 2 (by decide)]
  · let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2)
      (GaloisField.finrank p (n := 2) (by decide))
    let f := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
      (Algebra.lmul (ZMod p) (GaloisField p 2))
    refine ⟨Units.map f.toMonoidHom, Units.map_injective ?_⟩
    exact (LinearMap.toMatrixAlgEquiv b).injective.comp Algebra.lmul_injective
