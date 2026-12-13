import OMAStatements.S_mo_362442
import Mathlib

/-!
The composite with the right module isomorphism is left multiplication
by its value at one. Bijectivity makes this value a unit, and transporting
the left action conjugates the given automorphism by that unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_362442.main := by
  intro R A B _ _ _ _ _ _ _ g ψ hl hr φ
  have right (x c : A) : φ (x * c) = MulOpposite.op c • φ x :=
    φ.map_smul (MulOpposite.op c) x
  let t := ψ (φ 1)
  have e (x : A) : ψ (φ x) = t * x := by
    calc
      _ = ψ (φ (1 * x)) := by rw [one_mul]
      _ = _ := by rw [right, hr]
  let s := φ.symm (ψ.symm 1)
  have ts : t * s = 1 := by rw [← e, show φ s = ψ.symm 1 from φ.apply_symm_apply _, ψ.apply_symm_apply]
  have st : s * t = 1 := by
    apply φ.injective
    apply ψ.injective
    rw [e, e, ← mul_assoc, ts, one_mul, mul_one]
  let u : Aˣ := ⟨t, s, ts, st⟩
  let f : A ≃ₐ[R] A := {
    toFun := fun a => s * g a * t
    invFun := fun a => g.symm (t * a * s)
    left_inv := fun a => by
      simp only [← mul_assoc, ts, one_mul]
      rw [mul_assoc, ts, mul_one, g.symm_apply_apply]
    right_inv := fun a => by
      change s * g (g.symm (t * a * s)) * t = a
      rw [g.apply_symm_apply, ← mul_assoc, ← mul_assoc, st, one_mul, mul_assoc, st, mul_one]
    map_add' := fun a b => by rw [map_add, mul_add, add_mul]
    map_mul' := fun a b => by
      rw [map_mul, mul_assoc (s * g a) t, ← mul_assoc t, ← mul_assoc t, ts, one_mul]
      simp only [mul_assoc]
    commutes' := fun r => by
      rw [g.commutes, ← Algebra.commutes r s, mul_assoc, st, mul_one] }
  have eq (a : A) : t * f a = g a * t := by
    change t * (s * g a * t) = _
    rw [← mul_assoc, ← mul_assoc, ts, one_mul]
  refine ⟨f, ?_, ⟨u, fun _ => rfl⟩, ?_, ?_⟩
  · intro a
    apply φ.injective
    rw [φ.apply_symm_apply]
    apply ψ.injective
    rw [e, eq, hl]
  · intro a x c
    apply ψ.injective
    rw [e, hl, hr, e, ← mul_assoc, ← mul_assoc, eq]
    simp only [mul_assoc]
  · intro y
    refine ⟨φ.symm y, ?_⟩
    rw [← right, one_mul, φ.apply_symm_apply]
