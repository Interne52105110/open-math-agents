import OMAStatements.S_mo_325381
import Mathlib

/-!
The logarithmic derivative respects restriction and turns products
into sums. Differentiating a unit times its inverse accounts for the
negative sign. Changing lifts then adds exactly the given coboundary.
-/

open OMA.S_mo_325381 in
theorem OMA.solution : type_of% @OMA.S_mo_325381.main := by
  intro I A g
  have prod (U : Set I) {M : Type _} [AddCommGroup M] [Module (A.ring U) M]
      [Module ℂ M] [IsScalarTower ℂ (A.ring U) M] (d : Derivation ℂ (A.ring U) M)
      (x y : (A.ring U)ˣ) :
      logDerivative d x + logDerivative d y = logDerivative d (x*y) := by
    unfold logDerivative
    rw [Units.val_mul, Derivation.leibniz, smul_add, ← mul_smul, ← mul_smul,
      mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul, mul_one,
      mul_right_comm, Units.inv_mul, one_mul, add_comm]
  have inverse (U : Set I) {M : Type _} [AddCommGroup M] [Module (A.ring U) M]
      [Module ℂ M] [IsScalarTower ℂ (A.ring U) M] (d : Derivation ℂ (A.ring U) M)
      (x : (A.ring U)ˣ) :
      (x : A.ring U) • d (↑x⁻¹ : A.ring U) = -logDerivative d x := by
    apply eq_neg_of_add_eq_zero_left
    simpa [logDerivative] using d.leibniz (x : A.ring U) (↑x⁻¹ : A.ring U) |>.symm
  have res {U V : Set I} (h : U ⊆ V) (x : (A.ring U)ˣ) :
      (forms A).restrict h (logDerivative (KaehlerDifferential.D ℂ (A.ring U)) x) =
        logDerivative (KaehlerDifferential.D ℂ (A.ring V))
          (Units.map (A.restrict h).toRingHom.toMonoidHom x) := by
    let f := A.restrict h
    let _ : Algebra (A.ring U) (A.ring V) := f.toRingHom.toAlgebra
    let _ : IsScalarTower ℂ (A.ring U) (A.ring V) :=
      IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
    change KaehlerDifferential.map ℂ ℂ (A.ring U) (A.ring V)
      ((↑x⁻¹ : A.ring U) • KaehlerDifferential.D ℂ (A.ring U) x) = _
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul (A.ring V)]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    unfold lineForm
    rw [res, res, res, prod, g.cocycle]
  · funext i j
    simp [frameForm, frameTransport, lineForm, logDerivative]
  · funext i j
    simp [jetForm, operatorTransport, lineForm]
    exact inverse _ _ _
  · intro i j d a f
    have e := inverse _ d (g.unit i j)
    simp only [smul_eq_mul, logDerivative] at e
    unfold operatorTransport frameTransport
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, Units.val_one, one_mul, mul_one]
    linear_combination f * e +
      d f * (Units.mul_inv (g.unit i j))
  intro v a
  have cv (i j) : cup g v i j = logDerivative (v.on (pair i j)) (g.unit i j) := by
    simp [cup, lineForm, logDerivative, Derivation.liftKaehlerDifferential_comp_D]
  have rv {U V : Set I} (h : U ⊆ V) (x : (A.ring U)ˣ) :
      (functions A).restrict h (logDerivative (v.on U) x) =
        logDerivative (v.on V) (Units.map (A.restrict h).toRingHom.toMonoidHom x) := by
    change A.restrict h ((↑x⁻¹ : A.ring U) * v.on U x) = _
    rw [map_mul, ← v.compatible]
    rfl
  have hc : closed (functions A) (-cup g v) := by
    intro i j k
    simp only [Pi.neg_apply, map_neg, cv, rv, ← neg_add, prod, g.cocycle]
  have eq : operatorDelta g v a = -cup g v + coboundary (functions A) a := by
    funext i j
    rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, Pi.neg_apply, cv]
    unfold operatorDelta operatorTransport coboundary
    rw [mul_one, smul_add, inverse, ← mul_smul, Units.mul_inv, one_smul,
      Derivation.map_one_eq_zero, zero_add]
    exact add_sub_assoc _ _ _
  have hd : closed (functions A) (operatorDelta g v a) := by
    rw [eq]
    intro i j k
    simp only [Pi.add_apply, map_add]
    rw [add_add_add_comm, hc i j k]
    congr 1
    unfold coboundary
    simp only [map_sub]
    change (A.restrict _ (A.restrict _ (a j)) - A.restrict _ (A.restrict _ (a i))) +
      (A.restrict _ (A.restrict _ (a k)) - A.restrict _ (A.restrict _ (a j))) =
      A.restrict _ (A.restrict _ (a k)) - A.restrict _ (A.restrict _ (a i))
    simp only [A.restrict_trans]
    abel
  refine ⟨hc, hd, eq, Eq.symm (Quot.sound ?_)⟩
  exact ⟨a, fun i j => congrFun (congrFun eq i) j⟩
