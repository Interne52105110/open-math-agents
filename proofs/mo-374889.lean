import OMAStatements.S_mo_374889
import Mathlib

/-!
Diffeomorphism is the orbit relation. With trivial mapping class group
each unoriented class lifts to the pair of concordance classes of a
representative and its reversal. Use reflection on a finite interval
and translation on a two-element group for the two examples.
-/

open OMA.S_mo_374889 in
theorem OMA.solution : type_of% @OMA.S_mo_374889.main := by
  classical
  have de (S : SmoothingSystem) (x y : S.Smooth)
      (e : Quot.mk (Diffeo S) x = Quot.mk (Diffeo S) y) : Diffeo S x y := by
    let r : Setoid S.Smooth := {
      r := Diffeo S
      iseqv := ⟨fun a => ⟨S.one,S.one_act a⟩,by
        rintro a _ ⟨g,rfl⟩
        exact ⟨S.inv g,by rw [← S.mul_act,S.inv_mul,S.one_act]⟩,by
        rintro a _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
        exact ⟨S.mul h g,S.mul_act _ _ _⟩⟩
    }
    exact @Quotient.exact _ r x y e
  have sur (S : SmoothingSystem) (h : HCobordism S) (d : DiffeoClasses S) :
      ∃ c, concToDiffeo S h c = d := by
    induction d using Quot.ind with
    | _ s => exact ⟨Quot.mk _ s,rfl⟩
  have dc (S : SmoothingSystem) (t : TrivialTopMCG S) (x y : S.Smooth)
      (h : Diffeo S x y) : S.Concordant x y := by
    obtain ⟨g,rfl⟩ := h
    exact S.conc_of_topConc g x (t g)
  have bij (S : SmoothingSystem) (h : HCobordism S) (t : TrivialTopMCG S) :
      IsBijective (concToDiffeo S h) := by
    refine ⟨?_,sur S h⟩
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact fun e => Quot.sound (dc S t a b (de S a b e))
  refine ⟨?_,fun S h t => ⟨fun a b => ⟨h a b,dc S t a b⟩,bij S h t⟩,?_,?_,?_⟩
  · intro S h
    refine ⟨sur S h,?_⟩
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        constructor
        · intro e
          obtain ⟨g,rfl⟩ := de S a b e
          exact ⟨Quot.mk _ g,rfl⟩
        · rintro ⟨m,em⟩
          induction m using Quot.ind with
          | _ g =>
            exact Eq.trans (Quot.sound (show Diffeo S a (S.act g a) from ⟨g,rfl⟩))
              (congrArg (concToDiffeo S h) em)
  · intro S h t
    constructor
    · rintro k ⟨f,hf,sf⟩
      choose g hg using fun i => sur S h (f i)
      refine ⟨g,fun i j e => hf i j ((hg i).symm.trans ((congrArg _ e).trans (hg j))),?_⟩
      intro c
      obtain ⟨i,hi⟩ := sf (concToDiffeo S h c)
      exact ⟨i,(bij S h t).1 _ _ ((hg i).trans hi)⟩
    · rintro R k ⟨f,hf⟩
      let q : S.Smooth → ConcClasses S := Quot.mk S.Concordant
      let p (x : S.Smooth) : Set (ConcClasses S) := {q x,q (R.rev x)}
      have same (x y) (e : Diffeo S x y) : p x = p y := by
        have a : q x = q y := Quot.sound (dc S t _ _ e)
        have b : q (R.rev x) = q (R.rev y) := Quot.sound (R.rev_conc _ _ (dc S t _ _ e))
        unfold p
        rw [a,b]
      let P : UnorientedDiffeoClasses S R → Set (ConcClasses S) :=
        Quot.lift p (by
          intro x y e
          rcases e with e | e
          · exact same x y e
          · rw [← same _ _ e]
            unfold p
            rw [R.rev_involution]
            exact Set.pair_comm _ _)
      have rep (i : Fin k) : ∃ a : S.Smooth, Quot.mk (UnorientedDiffeo S R) a = f i :=
        Quot.exists_rep _
      choose a ha using rep
      rw [two_mul]
      refine ⟨Fin.append (fun i => q (a i)) (fun i => q (R.rev (a i))),?_⟩
      intro c
      induction c using Quot.ind with
      | _ x =>
        obtain ⟨i,hi⟩ := hf (Quot.mk _ x)
        have e : p (a i) = p x := congrArg P ((ha i).trans hi)
        have m : q x ∈ p (a i) := e.symm ▸ (show q x ∈ p x from Set.mem_insert _ _)
        rcases Set.mem_insert_iff.mp m with l | r
        · exact ⟨Fin.castAdd k i,(Fin.append_left _ _ i).trans l.symm⟩
        · exact ⟨Fin.natAdd k i,(Fin.append_right _ _ i).trans (Set.mem_singleton_iff.mp r).symm⟩
  · let S : SmoothingSystem := {
      Smooth := Fin 28
      Homeo := Unit
      one := ()
      mul := fun _ _ => ()
      inv := fun _ => ()
      mul_assoc := fun _ _ _ => rfl
      one_mul := fun _ => rfl
      mul_one := fun _ => rfl
      inv_mul := fun _ => rfl
      mul_inv := fun _ => rfl
      act := fun _ x => x
      one_act := fun _ => rfl
      mul_act := fun _ _ _ => rfl
      IsTopConcordant := fun _ => True
      topConc_one := trivial
      topConc_mul := fun _ _ _ _ => trivial
      topConc_inv := fun _ _ => trivial
      topConc_conj := fun _ _ _ => trivial
      Concordant := Eq
      conc_refl := fun _ => rfl
      conc_symm := fun _ _ e => e.symm
      conc_trans := fun _ _ _ e f => e.trans f
      conc_of_topConc := fun _ _ _ => rfl
      conc_act := fun _ _ _ e => e
    }
    let R : OrientationReversal S :=
      ⟨Fin.rev,Fin.rev_rev,fun _ _ e => congrArg Fin.rev e,fun _ _ => ⟨(),rfl⟩⟩
    have card (r : Fin 28 → Fin 28 → Prop) (hr : ∀ x y, r x y → x = y) : HasCard (Quot r) 28 := by
      refine ⟨Quot.mk r,fun _ _ e => congrArg (Quot.lift id hr) e,fun x => Quot.exists_rep x⟩
    refine ⟨S,R,fun _ _ e => ⟨(),e⟩,fun _ => trivial,card _ (fun _ _ e => e),
      card (Diffeo S) (fun _ _ e => e.elim fun _ h => h),?_,
      (0 : Fin 28),(27 : Fin 28),Or.inr ⟨(),rfl⟩,by change (0 : Fin 28) ≠ 27; decide⟩
    refine ⟨fun i => Quot.mk _ (⟨i.val,by omega⟩ : Fin 28),?_⟩
    intro c
    induction c using Quot.ind with
    | _ x =>
      change Fin 28 at x
      by_cases h : x.val < 15
      · exact ⟨⟨x.val,h⟩,rfl⟩
      · refine ⟨⟨27-x.val,by omega⟩,Quot.sound (Or.inr ⟨(),?_⟩)⟩
        apply Fin.ext
        change 28 - (27 - x.val + 1) = x.val
        omega
  · let S : SmoothingSystem := {
      Smooth := ZMod 2
      Homeo := ZMod 2
      one := 0
      mul := (· + ·)
      inv := Neg.neg
      mul_assoc := add_assoc
      one_mul := zero_add
      mul_one := add_zero
      inv_mul := neg_add_cancel
      mul_inv := add_neg_cancel
      act := (· + ·)
      one_act := zero_add
      mul_act := add_assoc
      IsTopConcordant := fun g => g = 0
      topConc_one := rfl
      topConc_mul := by rintro _ _ rfl rfl; exact zero_add _
      topConc_inv := by rintro _ rfl; exact neg_zero
      topConc_conj := by rintro g _ rfl; rw [add_zero,add_neg_cancel]
      Concordant := Eq
      conc_refl := fun _ => rfl
      conc_symm := fun _ _ e => e.symm
      conc_trans := fun _ _ _ e f => e.trans f
      conc_of_topConc := by rintro _ x rfl; exact (zero_add x).symm
      conc_act := fun g _ _ e => congrArg (g + ·) e
    }
    exact ⟨S,fun x _ e => ⟨(0 : ZMod 2),(zero_add x).trans e⟩,
      fun t => one_ne_zero (t (1 : ZMod 2)),(0 : ZMod 2),(1 : ZMod 2),
      ⟨(1 : ZMod 2),add_zero _⟩,show (0 : ZMod 2) ≠ 1 from zero_ne_one⟩
