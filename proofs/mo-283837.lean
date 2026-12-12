import OMAStatements.S_mo_283837
import Mathlib

/-!
Extend an endomorphism by projecting onto the range and then including the result.
The projection splits the inclusion, and the corner equation gives the other inverse.
-/

open OMA.S_mo_283837 in
theorem OMA.solution : type_of% @OMA.S_mo_283837.main := by
  intro A _ n e he
  let E := Matrix.mulVecLin e
  let R := LinearMap.range E
  let p : (Fin n → A) →ₗ[A] R := E.rangeRestrict
  let j := R.subtype
  have pj (x : R) : p (j x) = x := by
    obtain ⟨_, y, rfl⟩ := x
    apply Subtype.ext
    change Matrix.toLin' e (Matrix.toLin' e y) = Matrix.toLin' e y
    rw [← Matrix.toLin'_mul_apply, he]
  let F (f : Module.End A R) := j.comp (f.comp p)
  let B (f : Module.End A R) : CornerRing A n e he :=
    ⟨Matrix.toLin'.symm (F f), by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearEquiv.apply_symm_apply]
      apply LinearMap.ext
      intro x
      change j (p (j (f (p (j (p x)))))) = j (f (p x))
      rw [pj, pj]⟩
  have hb (f : Module.End A R) : Matrix.toLin' (B f).val = F f :=
    Matrix.toLin'.apply_symm_apply _
  have inj : Function.Injective B := by
    intro f g h
    have eq : F f = F g := by rw [← hb, ← hb, h]
    apply LinearMap.ext
    intro x
    have h' := LinearMap.congr_fun eq (j x)
    change j (f (p (j x))) = j (g (p (j x))) at h'
    rw [pj] at h'
    exact Subtype.ext h'
  have extB (a b : CornerRing A n e he) (h : Matrix.toLin' a.val = Matrix.toLin' b.val) :
      a = b := by
    have h' := Matrix.toLin'.injective h
    cases a
    cases b
    congr 1
  have surj : Function.Surjective B := by
    intro a
    refine ⟨p.comp ((Matrix.toLin' a.val).comp j), extB _ _ ?_⟩
    rw [hb]
    have ha := congrArg Matrix.toLin' a.prop
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul] at ha
    exact ha
  refine ⟨RingEquiv.symm { Equiv.ofBijective B ⟨inj, surj⟩ with
    map_mul' := ?_, map_add' := ?_ }⟩
  · intro f g
    apply extB
    change Matrix.toLin' (B (f * g)).val = Matrix.toLin' ((B f).val * (B g).val)
    rw [Matrix.toLin'_mul, hb, hb, hb]
    apply LinearMap.ext
    intro x
    change j (f (g (p x))) = j (f (p (j (g (p x)))))
    rw [pj]
  · intro f g
    apply extB
    change Matrix.toLin' (B (f + g)).val = Matrix.toLin' ((B f).val + (B g).val)
    rw [map_add, hb, hb, hb]
    rfl
