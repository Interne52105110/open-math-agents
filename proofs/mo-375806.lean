import OMAStatements.S_mo_375806
import Mathlib

/-!
A permutation is determined by its forward map since the inverse is unique.
Lift each transition by left composition.
-/

open OMA.S_mo_375806 in
theorem OMA.solution : type_of% @OMA.S_mo_375806.main := by
  intro C n F
  have extp {A : Type} (p q : Perm A) (h : p.f = q.f) : p = q := by
    have e : p.inv = q.inv := by
      funext x
      exact (q.left (p.inv x)).symm.trans (congrArg q.inv (by rw [← h, p.right]))
    cases p
    cases q
    cases h
    cases e
    rfl
  let lift (p : Perm (Fin n)) : Perm (Perm (Fin n)) :=
    ⟨compose p, compose ⟨p.inv,p.f,p.right,p.left⟩,
      fun q => extp _ _ (funext fun x => p.left (q.f x)),
      fun q => extp _ _ (funext fun x => p.right (q.f x))⟩
  let U : Descent C (Perm (Fin n)) :=
    ⟨fun r => lift (F.step r),
      fun r => C.enlarge _ _ _ (F.locally r) (fun _ h => congrArg lift h),
      fun u => by rw [F.unit]; exact extp _ _ (funext fun p => extp _ _ rfl),
      fun r s h => by rw [F.cocycle]; exact extp _ _ (funext fun p => extp _ _ rfl)⟩
  refine ⟨extp, U, ident, Perm.f, Perm.inv, fun _ => rfl,
    fun p i => ⟨p.left i,p.right i⟩, fun _ _ _ => rfl, ?_, ?_⟩
  · exact fun r p x => congrArg p.inv ((F.step r).left x)
  · intro r p q
    constructor
    · rintro rfl i
      rfl
    · exact fun h => extp _ _ (funext h).symm
