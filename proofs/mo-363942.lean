import OMAStatements.S_mo_363942
import Mathlib

/-!
Extend linear actions on the span of the variables by the universal property
of polynomial derivations. Evaluation at coordinate vectors recovers the action.
The product construction works componentwise.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_363942.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R L A _ _ _ _ _
    constructor
    · intro _ _ h
      let D (x : L) : Derivation R A A := Derivation.mk'
        { toFun := fun a => ⁅x, a⁆
          map_add' := lie_add x
          map_smul' := fun r a => lie_smul r x a }
        (by
          intro a b
          change ⁅x, a * b⁆ = a * ⁅x, b⁆ + b * ⁅x, a⁆
          rw [h, add_comm, mul_comm b])
      let ρ : L →ₗ⁅R⁆ Derivation R A A :=
        { toFun := D
          map_add' := fun x y => Derivation.ext (fun a => add_lie x y a)
          map_smul' := fun r x => Derivation.ext (fun a => smul_lie r x a)
          map_lie' := fun {x y} => Derivation.ext (fun a => lie_lie x y a) }
      have ho (x : L) : ⁅x, (1 : A)⁆ = 0 := (D x).map_one_eq_zero
      refine ⟨ho, ⟨ρ, fun _ _ => rfl, fun f hf =>
        LieHom.ext fun x => Derivation.ext (hf x)⟩, ?_⟩
      exact ⟨{ carrier := {a | ∀ x : L, ⁅x, a⁆ = 0}
               zero_mem' := fun x => lie_zero x
               one_mem' := ho
               add_mem' := fun ha hb x => by rw [lie_add, ha, hb, add_zero]
               mul_mem' := fun ha hb x => by rw [h, ha, hb, zero_mul, mul_zero, add_zero]
               algebraMap_mem' := fun r x => (D x).map_algebraMap r }, rfl⟩
    · intro ρ
      refine ⟨LieRingModule.compLieHom A ρ, LieModule.compLieHom A ρ, fun _ _ => rfl, ?_⟩
      intro x a b
      change ρ x (a * b) = ρ x a * b + a * ρ x b
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
  · intro R σ _ _ _
    let _ : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
    let e : σ → σ → R := fun j : σ => Pi.single j (1 : R)
    let F : (σ → R) →ₗ[R] MvPolynomial σ R :=
      { toFun := fun v => ∑ i, v i • X i
        map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
    let D (T : Module.End R (σ → R)) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
      mkDerivation R (fun j => F (T (e j)))
    have hx (T : Module.End R (σ → R)) (j : σ) : D T (X j) = F (T (e j)) :=
      mkDerivation_X _ _ _
    have hf (T : Module.End R (σ → R)) (v : σ → R) : D T (F v) = F (T v) := by
      have hv : ∑ i, v i • e i = v := by
        ext j
        simp [e, Finset.sum_apply, Pi.single_apply]
      change D T (∑ i, v i • X i) = _
      conv_rhs => rw [← hv]
      simp only [map_sum, map_smul, Derivation.map_smul_of_tower, hx]
    let Φ : Module.End R (σ → R) →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
      { toFun := D
        map_add' := by
          intro T U
          apply derivation_ext
          intro j
          simp [Derivation.add_apply, hx]
        map_smul' := by
          intro r T
          apply derivation_ext
          intro j
          simp [Derivation.smul_apply, hx]
        map_lie' := by
          intro T U
          apply derivation_ext
          intro j
          simp only [Derivation.commutator_apply, hx, hf, Ring.lie_def,
            LinearMap.sub_apply, Module.End.mul_apply, map_sub] }
    exact ⟨Φ, hx, fun Ψ h => LieHom.ext fun T =>
      derivation_ext fun j => (h T j).trans (hx T j).symm⟩
  · intro R σ _ _ _
    let _ : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
    intro Φ h
    refine ⟨?_, fun T r => derivation_C (Φ T) r, ?_, ?_⟩
    · intro T U he
      have hc (j : σ) : T (Pi.single j 1) = U (Pi.single j 1) := by
        ext i
        have hh := h T j
        rw [he, h] at hh
        have heval := congrArg (eval (Pi.single i (1 : R))) hh
        simpa [Algebra.smul_def, Pi.single_apply] using heval.symm
      apply LinearMap.ext
      intro v
      have hv : ∑ i, v i • Pi.single i (1 : R) = v := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [← hv]
      simp only [map_sum, map_smul, hc]
    · intro j
      rw [h]
      simp [Pi.single_apply]
    · intro L _ _ ψ
      exact ⟨Φ.comp ψ, fun x => h (ψ x)⟩
  · intro R L A B _ _ _ _ _ _ _ f g
    let D (x : L) : Derivation R (A × B) (A × B) := Derivation.mk'
      ((f x).toLinearMap.prodMap (g x).toLinearMap)
      (by
        intro a b
        exact Prod.ext ((f x).leibniz a.1 b.1) ((g x).leibniz a.2 b.2))
    refine ⟨{ toFun := D
              map_add' := ?_
              map_smul' := ?_
              map_lie' := ?_ }, fun _ _ _ => rfl⟩
    · intro x y
      apply Derivation.ext
      intro a
      change (f (x + y) a.1, g (x + y) a.2) = _
      rw [map_add, map_add]
      rfl
    · intro r x
      apply Derivation.ext
      intro a
      change (f (r • x) a.1, g (r • x) a.2) = _
      rw [map_smul, map_smul]
      rfl
    · intro x y
      apply Derivation.ext
      intro a
      change (f ⁅x, y⁆ a.1, g ⁅x, y⁆ a.2) = _
      rw [LieHom.map_lie, LieHom.map_lie]
      rfl
