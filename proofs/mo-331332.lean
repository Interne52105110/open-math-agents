import OMAStatements.S_mo_331332
import Mathlib

/-!
Include the corner into the quotient. Multiplication by the complement
kills all differences in the ideal and gives a corner representative of every class.
-/

open OMA.S_mo_331332 in
theorem OMA.solution : type_of% @OMA.S_mo_331332.main := by
  intro R _ p hp hc
  have ep : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have he : (1 - p) * (1 - p) = 1 - p := by rw [mul_sub, mul_one, ep, sub_zero]
  have central (r : R) : (1 - p) * r = r * (1 - p) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hc]
  refine ⟨he, central, ?_⟩
  let _ : Ring (Corner R (1 - p)) := cornerRing (1 - p) he central
  let c := idealCon p hc
  let F : Corner R (1 - p) → c.Quotient := fun x => c.mk' x.val
  have bij : Function.Bijective F := by
    constructor
    · intro x y h
      have rel : c x.val y.val := (RingCon.eq c).mp h
      obtain ⟨r, hr⟩ := rel
      apply Subtype.ext
      apply sub_eq_zero.mp
      calc
        x.val - y.val = (1 - p) * (x.val - y.val) := by rw [mul_sub, x.property, y.property]
        _ = 0 := by rw [hr, ← mul_assoc, ep, zero_mul]
    · intro q
      obtain ⟨r, rfl⟩ := c.mk'_surjective q
      refine ⟨⟨(1 - p) * r, by rw [← mul_assoc, he]⟩, ?_⟩
      apply Eq.symm
      apply (RingCon.eq c).mpr
      exact ⟨r, by change r - (1 - p) * r = p * r; rw [sub_mul, one_mul, sub_sub_cancel]⟩
  let E : Corner R (1 - p) ≃+* c.Quotient :=
    { toEquiv := Equiv.ofBijective F bij
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨E.symm⟩
