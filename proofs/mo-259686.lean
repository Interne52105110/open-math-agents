import OMAStatements.S_mo_259686
import Mathlib

/-!
Apply surjectivity to the family of singletons indexed by X. Conversely, evaluate at a chosen point.
-/

theorem OMA.solution : type_of% @OMA.S_mo_259686.main := by
  intro X
  constructor
  · intro h
    obtain ⟨⟨i, f⟩, e⟩ := (h X (fun _ => Unit)).2 (fun x => ⟨x, ()⟩)
    have he (x : X) : i = x := congrArg Sigma.fst (congrFun e x)
    exact ⟨⟨i⟩, ⟨fun x y => (he x).symm.trans (he y)⟩⟩
  · rintro ⟨⟨x⟩, hs⟩ ι Y
    let g : (X → Σ i, Y i) → Σ i, X → Y i := fun f => ⟨(f x).1, fun _ => (f x).2⟩
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨g, ?_, ?_⟩
    · rintro ⟨i, f⟩
      change (⟨i, fun _ => f x⟩ : Σ i, X → Y i) = ⟨i, f⟩
      exact congrArg (Sigma.mk i) (funext fun y => congrArg f (Subsingleton.elim x y))
    · intro f
      funext y
      exact congrArg f (Subsingleton.elim x y)
