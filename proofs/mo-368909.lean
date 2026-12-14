import OMAStatements.S_mo_368909
import Mathlib

/-!
Exactness puts every variation in the image of j, where all variations
vanish. This gives both the inverse and the iteration formula. A shear
of the integer plane gives the nontrivial example.
-/

open OMA.S_mo_368909 in
theorem OMA.solution : type_of% @OMA.S_mo_368909.main := by
  constructor
  · intro S
    let groupOf {A : Type} (g : AddAbGrp A) : AddCommGroup A :=
      let _ : Zero A := ⟨g.zero⟩
      let _ : Add A := ⟨g.add⟩
      let _ : Neg A := ⟨g.neg⟩
      { add := g.add
        zero := g.zero
        neg := g.neg
        add_assoc := g.add_assoc
        add_comm := g.add_comm
        zero_add := g.zero_add
        add_zero := fun x => (g.add_comm _ _).trans (g.zero_add x)
        neg_add_cancel := g.neg_add_cancel
        nsmul := nsmulRec
        zsmul := zsmulRec nsmulRec }
    let _ : AddCommGroup S.Hrel := groupOf S.gHrel
    let _ : AddCommGroup S.HA1 := groupOf S.gHA1
    have dadd (x y : S.Hrel) : S.d.toFun (x+y) = S.d.toFun x + S.d.toFun y :=
      S.d.map_add x y
    have dz : S.d.toFun 0 = 0 := by
      have e := dadd 0 0
      rw [zero_add] at e
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    have dn (x) : S.d.toFun (-x) = -S.d.toFun x := by
      suffices -S.d.toFun x + S.d.toFun x = S.d.toFun (-x) + S.d.toFun x from (add_right_cancel this).symm
      rw [neg_add_cancel, ← dadd, neg_add_cancel, dz]
    have im (x y) (h : S.d.toFun x = S.d.toFun y) :
        ∃ a, S.j.toFun a = x - y := by
      apply (S.exact_Hrel _).mp
      change S.d.toFun (x-y) = 0
      rw [sub_eq_add_neg, dadd, dn, h, add_neg_cancel]
    let V (p : UnipotentMonodromy S) : FactorHom S :=
      { hom := ⟨fun z => p.aut.toFun z - z, by
          intro x y
          change p.aut.toFun (S.gHrel.add x y) - (x+y) =
            (p.aut.toFun x - x) + (p.aut.toFun y - y)
          rw [p.aut.map_add]
          exact add_sub_add_comm _ _ _ _⟩
        vanish_j := fun x => by
          change p.aut.toFun (S.j.toFun x) - S.j.toFun x = 0
          rw [p.fix_j, sub_self]
        land_ker_d := fun z => (S.exact_Hrel _).mpr (im _ _ (p.fix_d z)) }
    have kill (D E : FactorHom S) (x) : D.hom.toFun (E.hom.toFun x) = 0 := by
      obtain ⟨a, ha⟩ := (S.exact_Hrel _).mp (E.land_ker_d x)
      rw [← ha]
      exact D.vanish_j a
    have da (D : FactorHom S) (x y) :
        D.hom.toFun (x+y) = D.hom.toFun x + D.hom.toFun y := D.hom.map_add x y
    let U (D : FactorHom S) : UnipotentMonodromy S :=
      { aut := {
          toFun := fun x => x + D.hom.toFun x
          invFun := fun x => x - D.hom.toFun x
          left_inv := by
            intro x
            rw [da, kill, add_zero, add_sub_cancel_right]
          right_inv := by
            intro x
            have e := da D (x - D.hom.toFun x) (D.hom.toFun x)
            rw [sub_add_cancel, kill, add_zero] at e
            rw [← e, sub_add_cancel]
          map_add := by
            intro x y
            change x+y + D.hom.toFun (x+y) = (x+D.hom.toFun x)+(y+D.hom.toFun y)
            rw [da, add_add_add_comm] }
        fix_j := fun x => by
          change S.j.toFun x + D.hom.toFun (S.j.toFun x) = _
          rw [D.vanish_j]
          exact add_zero _
        fix_d := fun x => by
          change S.d.toFun (x + D.hom.toFun x) = _
          rw [dadd, D.land_ker_d]
          exact add_zero _ }
    have plus (p : UnipotentMonodromy S) (x) : x + (V p).hom.toFun x = p.aut.toFun x :=
      by change x + (p.aut.toFun x - x) = _; abel
    have times (p : UnipotentMonodromy S) (n : ℕ) (z) :
        iter p.aut.toFun n z = z + OMA.S_mo_368909.nsmul S.gHrel n ((V p).hom.toFun z) := by
      induction n with
      | zero => exact (add_zero _).symm
      | succ n ih =>
        have e : (V p).hom.toFun (iter p.aut.toFun n z) = (V p).hom.toFun z := by
          clear ih
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [iter, ← plus p (iter _ n z), da, kill, add_zero, ih]
        rw [iter, ← plus p (iter _ n z), e, ih, add_assoc, add_comm _ ((V p).hom.toFun z)]
        rfl
    refine ⟨⟨V,U,fun _ _ => rfl,fun _ _ => rfl,plus,?_,?_,fun p => kill (V p) (V p),times⟩,
      ?_,?_,?_,?_,?_⟩
    · intro D z
      exact add_sub_cancel_left z (D.hom.toFun z)
    · intro p q z
      change p.aut.toFun (q.aut.toFun z) - z = (V p).hom.toFun z + (V q).hom.toFun z
      rw [← plus p (q.aut.toFun z), ← plus q z, da, kill, add_zero]
      abel
    · rintro p r h e _ ⟨z,rfl⟩
      rw [← h, e]
    · intro p h e z
      obtain ⟨x, rfl⟩ := (S.exact_Hrel z).mp (h _ ((S.exact_HA1 _).mpr ⟨z,rfl⟩))
      exact e x
    · intro p h e z
      obtain ⟨x, hx⟩ := im _ _ (e z)
      exact sub_eq_zero.mp (hx.symm.trans ((S.exact_HX x).mpr (h x)))
    · intro p m h free z
      apply sub_eq_zero.mp
      apply free _ (im _ _ (p.fix_d z))
      have e := times p m z
      rw [h] at e
      exact add_left_cancel (e.symm.trans (add_zero z).symm)
    · intro p tors free z
      obtain ⟨m, hm, he⟩ := tors _ ⟨z,rfl⟩
      apply sub_eq_zero.mp
      apply free _ m hm (im _ _ (p.fix_d z))
      have mapn {A : Type} (g : AddAbGrp A) (f : S.Hrel → A)
          (h0 : f 0 = g.zero) (ha : ∀ x y, f (x+y) = g.add (f x) (f y)) (n : ℕ) :
          f (OMA.S_mo_368909.nsmul S.gHrel n z) = OMA.S_mo_368909.nsmul g n (f z) := by
        induction n with
        | zero => exact h0
        | succ n ih => exact (ha z _).trans (congrArg (g.add (f z)) ih)
      obtain ⟨x,hx⟩ := (S.exact_Hrel _).mp ((mapn S.gHA1 S.d.toFun dz dadd m).trans he)
      have v0 : (V p).hom.toFun 0 = 0 := by
        have e := da (V p) 0 0
        rw [zero_add] at e
        exact add_left_cancel (e.symm.trans (add_zero _).symm)
      exact (mapn S.gHrel _ v0 (da (V p)) m).symm.trans
        ((congrArg (V p).hom.toFun hx.symm).trans ((V p).vanish_j x))
  · let G : AddAbGrp ℤ := ⟨(· + ·),0,Neg.neg,add_assoc,zero_add,add_comm,neg_add_cancel⟩
    let P : AddAbGrp (ℤ × ℤ) := ⟨(· + ·),0,Neg.neg,add_assoc,zero_add,add_comm,neg_add_cancel⟩
    let S : RelHomSeq :=
      { HA := ℤ, HX := ℤ, Hrel := ℤ × ℤ, HA1 := ℤ, HX1 := ℤ
        gHA := G, gHX := G, gHrel := P, gHA1 := G, gHX1 := G
        i := ⟨fun _ => 0, fun _ _ => (zero_add (0 : ℤ)).symm⟩
        j := ⟨fun x => (x,0), fun _ _ => Prod.ext rfl (zero_add (0 : ℤ)).symm⟩
        d := ⟨Prod.snd, fun _ _ => rfl⟩
        i' := ⟨fun _ => 0, fun _ _ => (zero_add (0 : ℤ)).symm⟩
        exact_HX := by intro x; change (x,(0 : ℤ)) = (0,0) ↔ ∃ _ : ℤ, 0 = x; simp [eq_comm]
        exact_Hrel := by
          rintro ⟨x,y⟩
          change y = 0 ↔ ∃ a : ℤ, (a,(0 : ℤ)) = (x,y)
          simp [eq_comm]
        exact_HA1 := fun w => ⟨fun _ => ⟨(0,w),rfl⟩,fun _ => rfl⟩ }
    let p : UnipotentMonodromy S :=
      { aut := {
          toFun := fun z => (z.1+z.2,z.2)
          invFun := fun z => (z.1-z.2,z.2)
          left_inv := fun z => Prod.ext (add_sub_cancel_right z.1 z.2) rfl
          right_inv := fun z => Prod.ext (sub_add_cancel z.1 z.2) rfl
          map_add := fun x y => Prod.ext (add_add_add_comm x.1 y.1 x.2 y.2) rfl }
        fix_j := fun x => Prod.ext (add_zero (x : ℤ)) rfl
        fix_d := fun _ => rfl }
    refine ⟨S,p,fun h => ?_⟩
    exact absurd (congrArg Prod.fst (h (0,1))) (by decide)
