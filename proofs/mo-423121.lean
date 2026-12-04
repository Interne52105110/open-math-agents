import OMAStatements.S_mo_423121
import Mathlib

/-!
Evaluating a derivation on the variables gives an `A`-linear map from the derivations of the
polynomial ring `A` to `Fin n → A`. It is injective because a derivation is determined by its
values on the variables, and surjective because any choice of values extends to a derivation.
So the module of derivations is isomorphic to the free module `Fin n → A`, hence finite and
projective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423121.main := by
  intro k _ n
  show Module.Finite (MvPolynomial (Fin n) k)
      (Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) ∧
    Module.Projective (MvPolynomial (Fin n) k)
      (Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
  let φ : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Fin n → MvPolynomial (Fin n) k) :=
    { toFun := fun D i => D (MvPolynomial.X i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := fun D₁ D₂ h =>
    MvPolynomial.derivation_ext fun i => congrFun h i
  have hsurj : Function.Surjective φ := fun f =>
    ⟨MvPolynomial.mkDerivation k f, funext fun i => MvPolynomial.mkDerivation_X k f i⟩
  let e := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
