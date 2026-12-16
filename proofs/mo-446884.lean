import OMAStatements.S_mo_446884
import Mathlib

/-!
Compare sections pointwise and invert each transport automorphism.
The unit section at the basepoint distinguishes the two loop actions.
-/

open OMA.S_mo_446884 in
theorem OMA.solution : type_of% @OMA.S_mo_446884.main := by
  have extK {X : SmallGroupoid} {A : AbGrp} {P : Twist X A}
      {s t : TwistedK0 X A P} (h : ∀ x, s.sec x = t.sec x) : s = t := by
    cases s
    cases t
    congr
    exact funext h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y A f g P H
    let τ := homotopyTransport H P
    have inj (x : X.Obj) : Function.Injective (τ.iso x).toFun :=
      Function.LeftInverse.injective (τ.iso x).left_inv
    let back (t : TwistedK0 X A (pullbackTwist g P)) :
        TwistedK0 X A (pullbackTwist f P) :=
      ⟨fun x => (τ.iso x).invFun (t.sec x), by
        intro x y γ
        apply inj y
        rw [τ.natural, (τ.iso x).right_inv, (τ.iso y).right_inv, t.flat γ]⟩
    exact ⟨extK fun x => (τ.iso x).map_zero,
      fun s t => extK fun x => (τ.iso x).map_add _ _,
      ⟨back, fun s => extK fun x => (τ.iso x).left_inv _,
        fun t => extK fun x => (τ.iso x).right_inv _⟩,
      fun s => extK fun x => s.flat (H.path x)⟩
  · intro X Y A f g h P H J
    exact ⟨fun s => extK fun x => P.act_id _ _,
      fun s => extK fun x => P.act_comp (J.path x) (H.path x) _⟩
  · intro X Y A f g P H J
    refine ⟨fun s => extK fun x => (s.flat (H.path x)).trans (s.flat (J.path x)).symm,
      ?_, ?_⟩
    · intro e s x
      have u := congrArg (fun t => t.sec x) (e s)
      change (P.act (H.path x)).toFun (s.sec x) = (P.act (J.path x)).toFun (s.sec x) at u
      rw [P.act_comp, u, ← P.act_comp, Y.inv_comp, P.act_id]
    · intro e s
      apply extK
      intro x
      have u := congrArg (P.act (J.path x)).toFun (e s x)
      rw [← P.act_comp, Y.comp_assoc, Y.comp_inv, Y.id_comp] at u
      exact u
  · let H : Homotopy basepointMap basepointMap := ⟨fun _ => 1, by intros; rfl⟩
    let J := OMA.S_mo_446884.Homotopy.refl basepointMap
    let s : TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist) :=
      ⟨fun _ => 1, by intros; rfl⟩
    have ne : transportK0 (homotopyTransport H mobiusTwist) s ≠
        transportK0 (homotopyTransport J mobiusTwist) s := by
      intro e
      have u := congrArg (fun t => t.sec ()) e
      exact (by decide : (-1 : Int) ≠ 1) u
    refine ⟨⟨H, J, s, ne⟩, ?_, ?_⟩
    · rintro ⟨ψ, h⟩
      exact ne ((h H s).symm.trans (h J s))
    · intro t
      have e := t.flat (x := ()) (y := ()) 1
      change -(t.sec () : Int) = t.sec () at e
      change (t.sec () : Int) = 0
      exact (by omega : ∀ a : Int, -a = a → a = 0) _ e
  · intro X Y A f g P H J h s
    apply extK
    intro x
    change (P.act (H.path x)).toFun (s.sec x) = (P.act (J.path x)).toFun (s.sec x)
    rcases h with h | he
    · rw [h (H.path x) (J.path x)]
    · obtain ⟨e⟩ := he
      apply Function.LeftInverse.injective (e.iso (g.obj x)).left_inv
      rw [e.natural, e.natural]
      rfl
