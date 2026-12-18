import OMAStatements.S_mo_38741
import Mathlib

/-!
Equality in the quotient detects a regular unit ratio. Changes of bases
contribute unit determinants, whereas the polynomial variable is a nonunit.
-/

open OMA.S_mo_38741 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_38741.main := by
  have eqn : ∀ (R : Type) [CommRing R] [IsDomain R] (a b : (FractionRing R)ˣ),
      cartierEquation R a = cartierEquation R b ↔ a / b ∈ regularUnits R := by
    intro R _ _ a b
    have hh : cartierEquation R (a / b) = 1 ↔ a / b ∈ regularUnits R :=
      QuotientGroup.eq_one_iff _
    rw [← div_eq_one, ← hh, div_eq_mul_inv, div_eq_mul_inv, _root_.map_mul, map_inv]
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ n M hM a b
    rw [eqn, div_div]
  · intro R _ _ n M hM P Q
    have hp : IsUnit P.val.det := P.isUnit.map Matrix.detMonoidHom
    have hq : IsUnit Q.val.det := Q.isUnit.map Matrix.detMonoidHom
    refine ⟨by rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hp.ne_zero hM) hq.ne_zero, ?_⟩
    rw [eqn]
    refine ⟨hp.unit * hq.unit, ?_⟩
    suffices he : (Units.map (algebraMap R (FractionRing R)).toMonoidHom) (hp.unit * hq.unit) * jacobian M hM = jacobian (P.val * M * Q.val) (by rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hp.ne_zero hM) hq.ne_zero) by
      rw [← he, mul_div_cancel_right]
    apply Units.ext
    change (algebraMap R (FractionRing R)) (P.val.det * Q.val.det) *
      (algebraMap R (FractionRing R)) M.det =
      (algebraMap R (FractionRing R)) (P.val * M * Q.val).det
    rw [Matrix.det_mul, Matrix.det_mul, ← _root_.map_mul]
    congr 1
    ac_rfl
  · intro he
    obtain ⟨u, hu⟩ := (eqn _ _ _).mp he
    have h := congrArg Units.val hu
    simp [affineLineCoordinate, jacobian] at h
    exact Polynomial.not_isUnit_X (h ▸ u.isUnit)