import OMAStatements.S_mo_155690
import Mathlib

/-!
The two sections induce the same inverse of every bijective projection.
For smash products collapse all pairs containing a basepoint and lift
the resulting functions through the quotient. Check the group table
by cases.
-/

open OMA.S_mo_155690 in
theorem OMA.solution : type_of% @OMA.S_mo_155690.main := by
  constructor
  · have sec {O : Type} (S : A1SiteData O) (F : Presheaf S) (X : O) (a : F.val X) :
        F.map (S.i0 X) (F.map (S.proj X) a) = a := by
      rw [← F.map_comp, S.proj_i0, F.map_id]
    have inj {O : Type} (S : A1SiteData O) (F : Presheaf S) (X : O)
        (a b : F.val X) (h : F.map (S.proj X) a = F.map (S.proj X) b) : a = b := by
      rw [← sec S F X a, h, sec]
    refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · intro O S F
      constructor
      · constructor
        · intro h X
          refine ⟨sec S F X, ?_⟩
          intro b
          obtain ⟨a,rfl⟩ := (h X).2 b
          rw [sec]
        · intro h X
          exact ⟨inj S F X, fun b => ⟨_,(h X).2 b⟩⟩
      · intro h
        have eq (X : O) (b : F.val (S.cyl X)) : F.map (S.i0 X) b = F.map (S.i1 X) b := by
          obtain ⟨a,rfl⟩ := (h X).2 b
          rw [sec, ← F.map_comp, S.proj_i1, F.map_id]
        refine ⟨eq, ?_⟩
        rintro X Y f g ⟨H,rfl,rfl⟩ a
        rw [F.map_comp, F.map_comp, eq]
    · intro O S F h X
      obtain ⟨s,_,hs⟩ := h X
      exact ⟨inj S F X, fun b => ⟨F.map s b, by rw [← F.map_comp, hs, F.map_id]⟩⟩
    · rintro ⟨c,h⟩
      exact zero_ne_one (show (0 : ℤ) = 1 from congrFun h 1)
    · intro p q h
      exact Int.isUnit_iff.mp ⟨⟨p,q,h,by rw [mul_comm,h]⟩,rfl⟩
  · have ext {X Y : PointedType} (f g : PointedMap X Y) (h : ∀ x, f.toFun x = g.toFun x) :
        f = g := by
      cases f
      cases g
      congr
      exact funext h
    refine ⟨?_, ⟨?_, fun ⟨f⟩ => (f ()).elim⟩, ⟨?_, ?_⟩, ?_, ?_, by decide, ?_⟩
    · intro X Y
      refine ⟨⟨fun f x => f.toFun (some x),
        fun g => ⟨fun t => Option.elim t Y.pt g,rfl⟩, ?_, fun _ => rfl⟩⟩
      intro f
      apply ext
      intro x
      cases x
      · exact f.map_pt.symm
      · rfl
    · intro X
      refine ⟨⟨⟨fun _ => X.pt, rfl⟩, ?_⟩, ⟨⟨fun _ => (), rfl⟩, ?_⟩⟩
      · intro g
        apply ext
        rintro ⟨⟩
        exact g.map_pt
      · intro g
        apply ext
        intro x
        exact @Subsingleton.elim Unit _ _ _
    · intro X
      let f : Option Unit × X.Carrier → X.Carrier := fun p => p.1.elim X.pt (fun _ => p.2)
      have hz (p : Option Unit × X.Carrier) (h : p.1 = none ∨ p.2 = X.pt) : f p = X.pt := by
        rcases p with ⟨_|u,v⟩
        · rfl
        · exact h.resolve_left (by simp)
      have ok : ∀ a b, SmashRel sphereZero X a b → f a = f b := by
        rintro a b (rfl|⟨ha,hb⟩)
        · rfl
        · exact (hz a ha).trans (hz b hb).symm
      refine ⟨⟨Quot.lift f ok, fun x => Quot.mk _ (some (),x), ?_, fun _ => rfl⟩⟩
      apply Quot.ind
      rintro ⟨_|⟨⟩,x⟩
      · exact Quot.sound (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
      · rfl
    · intro X Y
      let f : Option X × Option Y → Option (X × Y) := fun p =>
        p.1.bind fun x => p.2.map fun y => (x,y)
      have hz (p : Option X × Option Y) (h : p.1 = none ∨ p.2 = none) : f p = none := by
        rcases p with ⟨_|x,_|y⟩
        · rfl
        · rfl
        · rfl
        · simp at h
      have ok : ∀ a b, SmashRel (addBasepoint X) (addBasepoint Y) a b → f a = f b := by
        rintro a b (rfl|⟨ha,hb⟩)
        · rfl
        · exact (hz a ha).trans (hz b hb).symm
      refine ⟨⟨fun p => Quot.mk _ (Option.map Prod.fst p, Option.map Prod.snd p),
        Quot.lift f ok, ?_, ?_⟩⟩
      · rintro (_|⟨x,y⟩) <;> rfl
      · apply Quot.ind
        rintro ⟨_|x,_|y⟩
        · rfl
        · exact Quot.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
        · exact Quot.sound (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
        · rfl
    · intro a b c
      cases a <;> cases b <;> cases c <;> rfl
    · intro a
      cases a <;> rfl
    · exact ⟨.r,rfl⟩
