import OMAStatements.S_mo_339031
import Mathlib

/-!
Conjugation has inverse conjugation by the inverse element.
Self-distributivity gives the braid relation on the first coordinate.
-/

open OMA.S_mo_339031 in
theorem OMA.solution : type_of% @OMA.S_mo_339031.main := by
  intro G _
  have hb (x : G) : Function.Bijective (conjOp x) := by
    exact (MulAut.conj x).bijective
  have hd (x y z : G) : conjOp x (conjOp y z) = conjOp (conjOp x y) (conjOp x z) := by
    unfold conjOp
    group
  refine ⟨fun x => ?_, hb, hd, ⟨?_, ?_⟩, ?_⟩
  · simp [conjOp, mul_assoc]
  · rintro ⟨x,y⟩ ⟨u,v⟩ h
    change (conjOp x y, x) = (conjOp u v, u) at h
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
    rw [(hb x).1 h₁]
  · rintro ⟨x,y⟩
    obtain ⟨z,hz⟩ := (hb y).2 x
    exact ⟨(y,z), Prod.ext hz rfl⟩
  · rintro ⟨x,y,z⟩
    exact Prod.ext (hd x y z).symm rfl
