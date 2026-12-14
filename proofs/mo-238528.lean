import OMAStatements.S_mo_238528
import Mathlib

/-!
Use parity to cancel the mixed terms. Descend operations to cycles modulo boundaries,
subtracting the homotopy at zero. Two opposite shears leave a third coordinate free.
-/

open OMA.S_mo_238528 in
theorem OMA.solution : type_of% @OMA.S_mo_238528.main := by
  let hom {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
      (h : ∀ x y, f (x+y) = f x + f y) : A →+ B :=
    { toFun := f, map_add' := h, map_zero' := by
        have e := h 0 0
        rw [zero_add] at e
        exact (add_left_cancel (show f 0 + 0 = f 0 + f 0 by rw [add_zero]; exact e)).symm }
  have neg {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
      (h : ∀ x y, f (x+y) = f x + f y) (x) : f (-x) = -f x := map_neg (hom f h) x
  have sub {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
      (h : ∀ x y, f (x+y) = f x + f y) (x y) : f (x-y) = f x - f y := map_sub (hom f h) x y
  have zz {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
      (h : ∀ x y, f (x+y) = f x + f y) : f 0 = 0 := map_zero (hom f h)
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro Ω E _ _ d H a D hm hd
    refine ⟨fun s t => by simp only [curv, hd.1], ?_, Iff.rfl, fun _ => rfl, ?_⟩
    · intro p α s ha
      unfold curv
      rw [hd.2 p α s ha, hd.1, hd.2 _ _ _ (hm.2.1 p α ha), hm.1, hm.2.2]
      by_cases hp : p % 2 = 0
      · simp [signAct, hp, show (p + 1) % 2 ≠ 0 by omega, hd.2 p α _ ha]
      · simp [signAct, hp, show (p + 1) % 2 = 0 by omega, neg D hd.1, hd.2 p α _ ha]
    · rintro g j ⟨hg,hj,hjg,hgj,ga,ja⟩
      refine ⟨⟨fun s t => by simp only [gaugeConj, hg, hd.1, hj], ?_⟩,
        fun s => by simp only [curv, gaugeConj, hgj], fun s => by simp only [gaugeConj, hgj]⟩
      intro p α s ha
      unfold gaugeConj
      rw [ga, hd.2 _ _ _ ha, hj, ja, hjg]
      unfold signAct
      split <;> simp only [neg j hj, ja]
  · intro C _ δ hd
    let Z (p) : Cocycle δ p := ⟨0, zz _ (hd.1 _)⟩
    let A (p) (x y : Cocycle δ p) : Cocycle δ p :=
      ⟨x.val + y.val, by rw [hd.1, x.property, y.property, zero_add]⟩
    let N (p) (x : Cocycle δ p) : Cocycle δ p :=
      ⟨-x.val, by rw [neg _ (hd.1 _), x.property, neg_zero]⟩
    let add (p) : Cohom δ p → Cohom δ p → Cohom δ p :=
      Quot.lift (r := CohomRel δ p) (fun x => Quot.lift (r := CohomRel δ p) (fun y => cohomClass (A p x y)) (by
        rintro y z ⟨u,hu⟩
        apply Quot.sound
        exact ⟨u, by simp only [A, add_sub_add_left_eq_sub, hu]⟩)) (by
          rintro x y ⟨u,hu⟩
          funext q
          induction q using Quot.ind with
          | _ z =>
            apply Quot.sound
            exact ⟨u, by simp only [A, add_sub_add_right_eq_sub, hu]⟩)
    let inv (p) : Cohom δ p → Cohom δ p :=
      Quot.lift (fun x => cohomClass (N p x)) (by
        rintro x y ⟨u,hu⟩
        apply Quot.sound
        exact ⟨-u, by change -x.val - -y.val = _; rw [neg _ (hd.1 _), ← hu]; abel⟩)
    refine ⟨add, fun p => cohomClass (Z p), inv, ?_, ?_, ?_, ?_, ?_⟩
    · intro p x y z
      induction x using Quot.ind
      induction y using Quot.ind
      induction z using Quot.ind
      apply congrArg (cohomClass (δ := δ) (p := p))
      exact Subtype.ext (add_assoc _ _ _)
    · intro p x y
      induction x using Quot.ind
      induction y using Quot.ind
      apply congrArg (cohomClass (δ := δ) (p := p))
      exact Subtype.ext (add_comm _ _)
    · intro p x
      induction x using Quot.ind
      constructor
      · apply congrArg (cohomClass (δ := δ) (p := p))
        exact Subtype.ext (zero_add _)
      · apply congrArg (cohomClass (δ := δ) (p := p))
        exact Subtype.ext (neg_add_cancel _)
    · intro p x
      let test : Cohom δ p → Prop := Quot.lift (fun a : Cocycle δ p => ∃ u, a.val = δ p u) (by
        rintro a b ⟨v,hv⟩
        apply propext
        constructor
        · rintro ⟨u,hu⟩
          exact ⟨u-v, by rw [sub _ (hd.1 _), ← hu, ← hv]; abel⟩
        · rintro ⟨u,hu⟩
          exact ⟨v+u, by rw [hd.1, ← hu, ← hv]; abel⟩)
      constructor
      · intro e
        change test (cohomClass x)
        rw [e]
        exact ⟨0, (zz _ (hd.1 p)).symm⟩
      · rintro ⟨u,hu⟩
        apply Quot.sound
        exact ⟨u, by simp [Z, hu]⟩
    · intro B _ ε he f g hf hg
      let mapC (t : ∀ p, C p → B p) (ht : IsCochainMap δ ε t) (p) (x : Cocycle δ p) :
          Cocycle ε p := ⟨t _ x.val, by rw [ht.2, x.property, zz _ (ht.1 _)]⟩
      let lift (t : ∀ p, C p → B p) (ht : IsCochainMap δ ε t) (p) :
          Cohom δ p → Cohom ε p :=
        Quot.lift (fun x => cohomClass (mapC t ht p x)) (by
          rintro x y ⟨u,hu⟩
          apply Quot.sound
          exact ⟨t p u, by simp only [mapC, ← sub _ (ht.1 _), hu, ht.2]⟩)
      refine ⟨lift f hf, lift g hg, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
      rintro ⟨h,hh⟩ p q
      induction q using Quot.ind with
      | _ x =>
        apply Quot.sound
        refine ⟨h p x.val - h p 0, ?_⟩
        have e := hh p 0
        rw [zz _ (hf.1 _), zz _ (hg.1 _), zz _ (hd.1 _), sub_self] at e
        change f _ x.val - g _ x.val = _
        rw [hh, x.property, sub _ (show ∀ a b, ε p (a+b) = ε p a + ε p b from he.1 p)]
        rw [sub_eq_add_neg, eq_neg_of_add_eq_zero_right e.symm]
  · intro E _ f g hf hg
    refine ⟨fun s => by simp only [curv, hf, hg]; abel, fun h => ⟨fun _ => hg, fun _ => h⟩⟩
  · let E := ℤ × ℤ × ℤ
    let f : E → E := fun x => (x.2.1,0,0)
    let g : E → E := fun x => (0,x.1,0)
    refine ⟨E, inferInstance, f, g, fun _ _ => rfl, fun _ _ => rfl,
      fun _ => rfl, fun _ => rfl, ⟨(1,0,0), by exact fun e => one_ne_zero (show (1 : ℤ) = 0 from congrArg Prod.fst e)⟩,
      ⟨(0,0,1),rfl⟩, ⟨(0,0,0),rfl⟩, ?_⟩
    let proj : Cohom (C := fun _ => E) (fun _ => g) 0 → ℤ :=
      Quot.lift (fun x : Cocycle (C := fun _ => E) (fun _ => g) 0 => x.val.2.2) (by
        rintro x y ⟨u,hu⟩
        exact sub_eq_zero.mp (congrArg (fun z : E => z.2.2) hu))
    intro e
    exact one_ne_zero (show (1 : ℤ) = 0 from congrArg proj e)
  · have sq (E : Type) [AddCommGroup E] (D F : E → E) (k : ℕ)
        (hd : ∀ s t, D (s+t) = D s + D t) (s : E) :
        endoDeriv D (k+1) (endoDeriv D k F) s = curv D (F s) - F (curv D s) := by
      by_cases h : k % 2 = 0
      · simp only [endoDeriv, signAct, h, show (k+1)%2 ≠ 0 by omega, if_true, if_false,
          sub D hd, curv]
        abel
      · simp only [endoDeriv, signAct, h, show (k+1)%2 = 0 by omega, if_true, if_false,
          sub D hd, neg D hd, curv]
        abel
    refine ⟨fun E _ D F k hd _ => sq E D F k hd, ?_, ?_⟩
    · rintro Ω E _ _ a D F k hd _ ⟨w,hw⟩ ha s
      rw [sq E D F k hd, hw, hw, ha, sub_self]
    · refine ⟨ℤ, ℤ, inferInstance, inferInstance, fun _ => id, id, fun _ _ => rfl,
        ⟨0,fun _ => rfl⟩, ⟨1,one_ne_zero⟩, ?_⟩
      intro F k _ _ s
      exact (sq ℤ id F k (fun _ _ => rfl) s).trans (sub_self _)
  · intro E _ D hd
    refine ⟨fun s h => (congrArg D h).trans (zz D hd),
      fun S hs h s e => ⟨h s e, h _ (hs s e)⟩, ?_, ?_⟩
    · let d : CurvQuot D → CurvQuot D := Quot.lift (fun x => curvQuotMk D (D x)) (by
        rintro x y ⟨u,hu⟩
        apply Quot.sound
        exact ⟨D u, by rw [← sub D hd, hu]; rfl⟩)
      refine ⟨d, fun _ => rfl, ?_⟩
      intro q
      induction q using Quot.ind with
      | _ x =>
        apply Quot.sound
        exact ⟨x, sub_zero _⟩
    · intro G _ f hf h
      refine ⟨Quot.lift f ?_, fun _ => rfl, ?_⟩
      · rintro x y ⟨u,hu⟩
        apply sub_eq_zero.mp
        rw [← sub f hf, hu, h]
      · intro g hg q
        induction q using Quot.ind
        exact hg _
