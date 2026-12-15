import OMAStatements.S_mo_476353
import Mathlib

/-!
Lift vanishing to a predicate on germs and descend the differential.
Pairs of integers with zero differential give a proper nonzero example.
-/

open OMA.S_mo_476353 in
theorem OMA.solution : type_of% @OMA.S_mo_476353.main := by
  constructor
  · intro T D N k
    have zero (m : ℕ) : VanishesNearNbhd T D N m (D.zero m) :=
      ⟨_,⟨T.isOpen_univ,fun _ _ => trivial⟩,D.vanishes_zero m _⟩
    have add (a b : D.Form k) (ha : VanishesNearNbhd T D N k a)
        (hb : VanishesNearNbhd T D N k b) : VanishesNearNbhd T D N k (D.add k a b) := by
      obtain ⟨U,⟨u,i⟩,p⟩ := ha
      obtain ⟨V,⟨v,j⟩,q⟩ := hb
      exact ⟨_,⟨T.isOpen_inter U V u v,fun x h => ⟨i x h,j x h⟩⟩,
        D.vanishes_add _ _ _ _ (D.vanishes_mono _ _ U _ (fun _ h => h.1) p)
          (D.vanishes_mono _ _ V _ (fun _ h => h.2) q)⟩
    have neg (a : D.Form k) (ha : VanishesNearNbhd T D N k a) :
        VanishesNearNbhd T D N k (D.neg k a) := by
      obtain ⟨U,u,p⟩ := ha
      exact ⟨U,u,D.vanishes_neg _ _ _ p⟩
    have diff (m : ℕ) (a : D.Form m) (ha : VanishesNearNbhd T D N m a) :
        VanishesNearNbhd T D N (m+1) (D.d m a) := by
      obtain ⟨U,u,p⟩ := ha
      exact ⟨U,u,D.vanishes_d _ _ _ u.1 p⟩
    refine ⟨zero k,add,neg,diff k,⟨fun m x => ⟨_,diff m _ x.2⟩,fun _ _ => rfl,
      fun m x => D.d_comp m x.1⟩,?_,?_⟩
    · refine ⟨fun _ _ h => Subtype.ext h,?_,?_⟩
      · intro c
        exact Quot.inductionOn c (fun a => ⟨a,rfl⟩)
      · intro b
        constructor
        · intro h
          let P : GermForm T D N k → Prop := Quot.lift (VanishesNearNbhd T D N k) (by
            intro x y r
            apply propext
            unfold GermRel at r
            constructor
            · intro hx
              have hy := neg _ (add _ _ (neg _ hx) r)
              have cancel (t : D.Form k) : D.add k (D.neg k t) t = D.zero k := by
                rw [D.add_comm, D.add_neg_cancel]
              rw [← D.add_assoc, cancel, D.zero_add] at hy
              have inv : D.neg k (D.neg k y) = y := by
                rw [← D.zero_add k (D.neg k (D.neg k y)), ← D.add_neg_cancel k y,
                  D.add_assoc, D.add_neg_cancel, D.add_comm, D.zero_add]
              rwa [inv] at hy
            · intro hy
              have hx := add _ _ r hy
              rw [D.add_assoc, D.add_comm k (D.neg k y), D.add_neg_cancel,
                D.add_comm, D.zero_add] at hx
              exact hx)
          have hb : P (Quot.mk (GermRel T D N k) b) := by
            rw [h]
            exact zero k
          exact ⟨⟨b,hb⟩,rfl⟩
        · rintro ⟨a,rfl⟩
          exact Quot.sound (add _ _ a.2 (neg _ (zero k)))
    · have compat (m : ℕ) (a b : D.Form m) (h : GermRel T D N m a b) :
          GermRel T D N (m+1) (D.d m a) (D.d m b) := by
        have r := diff m (D.add m a (D.neg m b)) h
        rw [D.d_add,D.d_neg] at r
        exact r
      refine ⟨fun m => Quot.map (D.d m) (compat m),fun _ _ => rfl,?_⟩
      intro m z
      refine Quot.inductionOn z ?_
      intro a
      change Quot.mk _ (D.d (m+1) (D.d m a)) = _
      rw [D.d_comp]
  · let T : TopSpace := ⟨Unit,fun _ => True,trivial,fun _ _ _ _ => trivial⟩
    let D : DeRhamComplex T := {
      Form := fun _ => ℤ × ℤ
      zero := fun _ => 0
      add := fun _ => (· + ·)
      neg := fun _ => Neg.neg
      add_assoc := fun _ => add_assoc
      add_comm := fun _ => add_comm
      zero_add := fun _ => zero_add
      add_neg_cancel := fun _ => add_neg_cancel
      d := fun _ _ => 0
      d_add := by simp
      d_neg := by simp
      d_comp := by intros; rfl
      VanishesOn := fun _ a _ => a.1 = 0
      vanishes_zero := by intros; rfl
      vanishes_add := by intro _ _ _ _ h g; simp [h,g]
      vanishes_neg := by intro _ _ _ h; simp [h]
      vanishes_mono := fun _ _ _ _ _ h => h
      vanishes_d := by intros; rfl }
    refine ⟨T,D,fun _ => True,⟨⟨((0,1) : ℤ × ℤ),_,⟨T.isOpen_univ,fun _ _ => trivial⟩,rfl⟩,
      ?_⟩,⟨((1,0) : ℤ × ℤ),?_⟩⟩
    · exact show ((0,1) : ℤ × ℤ) ≠ 0 by decide
    · rintro ⟨_,_,h⟩
      exact one_ne_zero (show (1 : ℤ) = 0 from h)
