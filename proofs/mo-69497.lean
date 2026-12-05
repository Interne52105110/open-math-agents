import OMAStatements.S_mo_69497
import Mathlib

/-!
An `A`-linear map `f : k → A` is determined by `f 1`, since `c = (algebraMap k A c) • 1` in `k`
gives `f c = c • f 1`; and `f 1` is an integral: `a * f 1 = f (ε a) = ε a • f 1`.
Conversely every integral `b` gives the `A`-linear map `c ↦ c • b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_69497.main := by
  intro k A _ _ _ ε I
  let _ : Module A k := Module.compHom k ε.toRingHom
  have hact : ∀ (a : A) (c : k), a • c = ε a * c := fun _ _ => rfl
  have hfc : ∀ (f : k →ₗ[A] A) (c : k), f c = c • f 1 := fun f c => by
    have h1 : c = (algebraMap k A c) • (1 : k) := by
      rw [hact, AlgHom.commutes, Algebra.algebraMap_self_apply, mul_one]
    calc f c = f ((algebraMap k A c) • (1 : k)) := by rw [← h1]
      _ = algebraMap k A c • f 1 := map_smul f _ _
      _ = c • f 1 := (Algebra.smul_def c (f 1)).symm
  have hmem : ∀ f : k →ₗ[A] A, f 1 ∈ I := fun f => by
    show ∀ a : A, a * f 1 = ε a • f 1
    intro a
    calc a * f 1 = a • f 1 := rfl
      _ = f (a • (1 : k)) := (map_smul f a 1).symm
      _ = f (ε a) := by rw [hact, mul_one]
      _ = ε a • f 1 := hfc f _
  let inv : I → (k →ₗ[A] A) := fun b =>
    { toFun := fun c => c • (b : A)
      map_add' := fun x y => add_smul x y _
      map_smul' := fun a c => by
        show (a • c) • (b : A) = a • (c • (b : A))
        rw [hact, mul_comm, mul_smul, ← b.2 a, smul_eq_mul, Algebra.mul_smul_comm] }
  exact ⟨{ toFun := fun f => ⟨f 1, hmem f⟩
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl
           invFun := inv
           left_inv := fun f => LinearMap.ext fun c => (hfc f c).symm
           right_inv := fun b => Subtype.ext (one_smul k (b : A)) }, fun _ => rfl⟩
