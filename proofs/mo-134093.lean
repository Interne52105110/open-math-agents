import OMAStatements.S_mo_134093
import Mathlib

/-!
Use finite labelled sets coded by sequences of finite coordinates, eventually
injective. Arrows preserve each coordinate partition. Amalgamate by assigning
fresh codes in the tail. A point would give compatible coordinate partitions
on all labels, hence by compactness an injection forbidden by Cantor.
-/

open OMA.S_mo_134093 Filter Function in
theorem OMA.solution : type_of% @OMA.S_mo_134093.main := by
  classical
  let B := ∀ n : ℕ, Fin (n+1)
  let O := Σ m : ℕ, (Fin m → Set B) ×
    {c : Fin m → B // ∀ᶠ n in atTop, Injective (fun i => c i n)}
  let D (X : O) := Fin X.1
  let l (X : O) : D X → Set B := X.2.1
  let c (X : O) : D X → B := X.2.2.val
  let H (Y X : O) := {f : D X → D Y //
    (∀ i, l Y (f i) = l X i) ∧
    ∀ n : ℕ, ∃ e : Equiv.Perm (Fin (n+1)), ∀ i, e (c X i n) = c Y (f i) n}
  have inj {Y X : O} (f : H Y X) : Injective f.val := by
    intro i j h
    obtain ⟨n, hn⟩ := X.2.2.property.exists
    obtain ⟨e, he⟩ := f.property.2 n
    apply hn
    apply e.injective
    rw [he, he, h]
  let C : SmallCat := {
    Ob := O
    Hom := H
    id := fun _ => ⟨id, fun _ => rfl, fun _ => ⟨Equiv.refl _, fun _ => rfl⟩⟩
    comp := fun g f => ⟨f.val ∘ g.val, fun i => (f.property.1 _).trans (g.property.1 i),
      fun n => by
        obtain ⟨e, he⟩ := g.property.2 n
        obtain ⟨d, hd⟩ := f.property.2 n
        exact ⟨e.trans d, fun i => (congrArg d (he i)).trans (hd _)⟩⟩
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    comp_assoc := fun _ _ _ => rfl }
  have ore : IsRightOre C := by
    intro X Y Z f g
    change O at X Y Z
    change H Y X at f
    change H Z X at g
    let T := {z : D Z // z ∉ Set.range g.val}
    let A := D Y ⊕ T
    let i : D Y → A := Sum.inl
    let j (z : D Z) : A := if h : z ∈ Set.range g.val then
      i (f.val h.choose) else Sum.inr ⟨z,h⟩
    have comm (x : D X) : j (g.val x) = i (f.val x) := by
      have h : g.val x ∈ Set.range g.val := ⟨x,rfl⟩
      rw [show j (g.val x) = i (f.val h.choose) from dif_pos h, inj g h.choose_spec]
    have splitZ (z : D Z) : (∃ x, z = g.val x) ∨ ∃ t : T, z = t.val := by
      by_cases h : z ∈ Set.range g.val
      · exact .inl ⟨_, h.choose_spec.symm⟩
      · exact .inr ⟨⟨z,h⟩,rfl⟩
    have jt (t : T) : j t.val = Sum.inr t := dif_neg t.property
    have ji : Injective j := by
      intro a b
      rcases splitZ a with ⟨x,rfl⟩ | ⟨t,rfl⟩ <;>
        rcases splitZ b with ⟨y,rfl⟩ | ⟨u,rfl⟩ <;> simp only [comm, jt, i]
      · exact fun h => congrArg g.val (inj f (Sum.inl.inj h))
      · intro h; cases h
      · intro h; cases h
      · exact fun h => congrArg Subtype.val (Sum.inr.inj h)
    let L : A → Set B := Sum.elim (l Y) (fun t => l Z t.val)
    have lj (z : D Z) : L (j z) = l Z z := by
      rcases splitZ z with ⟨x,rfl⟩ | ⟨t,rfl⟩
      · rw [comm]
        exact (f.property.1 x).trans (g.property.1 x).symm
      · rw [jt]; rfl
    choose p hp using f.property.2
    choose q hq using g.property.2
    let r (n : ℕ) := (q n).symm.trans (p n)
    let E := Fintype.equivFin A
    let good (n : ℕ) := Fintype.card A ≤ n+1 ∧ Injective (fun y => c Y y n) ∧
      Injective (fun z => c Z z n)
    have ev : ∀ᶠ n in atTop, good n := by
      filter_upwards [eventually_ge_atTop (Fintype.card A), Y.2.2.property,
        Z.2.2.property] with n hn hy hz using ⟨Nat.le_succ_of_le hn,hy,hz⟩
    let b (a : A) : B := fun n => if h : good n then Fin.castLE h.1 (E a)
      else Sum.elim (fun y => c Y y n) (fun t : T => r n (c Z t.val n)) a
    have bi (n : ℕ) (h : good n) : Injective (fun a => b a n) := by
      intro x y he
      simp only [b, dif_pos h] at he
      exact E.injective (Fin.castLE_injective h.1 he)
    let W : O := ⟨Fintype.card A, L ∘ E.symm, b ∘ E.symm,
      ev.mono fun n h => (bi n h).comp E.symm.injective⟩
    have liftMap (U : O) (k : D U → A) (hl : ∀ a, L (k a) = l U a)
        (hb : ∀ n, ∃ d : Equiv.Perm (Fin (n+1)), ∀ a, d (c U a n) = b (k a) n) :
        ∃ v : H W U, v.val = E ∘ k := by
      refine ⟨⟨E ∘ k, ?_, ?_⟩, rfl⟩
      · intro a
        change L (E.symm (E (k a))) = _
        rw [Equiv.symm_apply_apply, hl]
      · intro n
        obtain ⟨d,hd⟩ := hb n
        refine ⟨d, fun a => ?_⟩
        change _ = b (E.symm (E (k a))) n
        rw [Equiv.symm_apply_apply, hd]
    obtain ⟨u,hu⟩ := liftMap Y i (fun _ => rfl) (by
      intro n
      by_cases h : good n
      · exact Equiv.Perm.exists_extending_pair _ _ h.2.1 ((bi n h).comp Sum.inl_injective)
      · exact ⟨Equiv.refl _, fun _ => by simp [b, h, i]⟩)
    obtain ⟨v,hv⟩ := liftMap Z j lj (by
      intro n
      by_cases h : good n
      · exact Equiv.Perm.exists_extending_pair _ _ h.2.2 ((bi n h).comp ji)
      refine ⟨r n, fun z => ?_⟩
      rcases splitZ z with ⟨x,rfl⟩ | ⟨t,rfl⟩
      · rw [comm, ← hq]
        simp [r, b, h, i, hp]
      · rw [jt]
        simp [b, h])
    refine ⟨W,u,v,Subtype.ext ?_⟩
    change u.val ∘ f.val = v.val ∘ g.val
    rw [hu,hv]
    funext x
    exact congrArg E (comm x).symm
  let zeroObj : O := ⟨0, Fin.elim0, Fin.elim0, Eventually.of_forall fun _ => fun a => Fin.elim0 a⟩
  let oneObj (s : Set B) : O := ⟨1, fun _ => s, fun _ _ => 0,
    Eventually.of_forall fun _ => fun _ _ _ => Subsingleton.elim _ _⟩
  let terminal (X : O) : H X zeroObj :=
    ⟨Fin.elim0, fun a => Fin.elim0 a, fun _ => ⟨Equiv.refl _, fun a => Fin.elim0 a⟩⟩
  have conn : IsConnectedCat C := by
    refine ⟨⟨zeroObj⟩, fun X Y => ?_⟩
    obtain ⟨W,u,v,_⟩ := ore (X := zeroObj) (Y := X) (Z := Y) (terminal X) (terminal Y)
    exact ⟨W,⟨u⟩,⟨v⟩⟩
  constructor
  · refine ⟨C,conn,ore,⟨zeroObj,oneObj ∅,fun h => Nat.zero_ne_one (congrArg Sigma.fst h)⟩,⟨?_⟩⟩
    intro P
    obtain ⟨X,⟨x⟩⟩ := P.nonempty
    have points (s : Set B) : Nonempty (P.obj (oneObj s)) := by
      obtain ⟨W,⟨u⟩,⟨v⟩⟩ := conn.2 X (oneObj s)
      obtain ⟨w,_⟩ := P.continuous u x
      exact ⟨P.map v w⟩
    let a (s : Set B) := Classical.choice (points s)
    let I := Σ Y : C.Ob, P.obj Y
    have : Nonempty I := ⟨⟨X,x⟩⟩
    let R (y : I) (s : Set B) := {f : C.Hom y.1 (oneObj s) // P.map f y.2 = a s}
    let pos (y : I) (s : Set B) (f : R y s) : D y.1 := f.val.val 0
    have unique (y : I) (s : Set B) (f g : R y s) : pos y s f = pos y s g := by
      obtain ⟨W,h,_,he,_⟩ := P.equalizer f.val g.val y.2 (f.property.trans g.property.symm)
      apply inj (show H W y.1 from h)
      exact congrArg (fun k : H W (oneObj s) => k.val 0) he
    let F (y : I) : Set (Set B → B) :=
      ⋂ (s : Set B) (t : Set B) (f : R y s) (g : R y t) (n : ℕ)
        (_ : c y.1 (pos y s f) n ≠ c y.1 (pos y t g) n),
          {d | d s n ≠ d t n}
    have closed (y : I) : IsClosed (F y) := by
      unfold F
      refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun n => isClosed_iInter fun _ => ?_
      let k : (Set B → B) → Fin (n+1) × Fin (n+1) := fun d => (d s n, d t n)
      have hk : Continuous k := by unfold k; fun_prop
      exact (isClosed_discrete (s := {p : Fin (n+1) × Fin (n+1) | p.1 ≠ p.2})).preimage hk
    have ne (y : I) : (F y).Nonempty := by
      let d (s : Set B) : B := if h : Nonempty (R y s) then
          c y.1 (pos y s (Classical.choice h)) else fun _ => 0
      have hd (s : Set B) (f : R y s) : d s = c y.1 (pos y s f) := by
        unfold d
        rw [dif_pos (show Nonempty (R y s) from ⟨f⟩), unique y s _ f]
      refine ⟨d, ?_⟩
      simp only [F, Set.mem_iInter, Set.mem_ofPred_eq]
      intro s t f g n h
      rw [hd s f, hd t g]
      exact h
    have mono (y z : I) (u : C.Hom z.1 y.1) (hu : P.map u z.2 = y.2) : F z ⊆ F y := by
      intro d hd
      simp only [F, Set.mem_iInter, Set.mem_ofPred_eq] at hd ⊢
      let pull (s : Set B) (f : R y s) : R z s :=
        ⟨C.comp f.val u, by rw [P.map_comp, hu]; exact f.property⟩
      intro s t f g n h
      apply hd s t (pull s f) (pull t g) n
      obtain ⟨e,he⟩ := u.property.2 n
      change c z.1 (u.val (pos y s f)) n ≠ c z.1 (u.val (pos y t g)) n
      rw [← he, ← he]
      exact e.injective.ne h
    have dir : Directed (· ⊇ ·) F := by
      intro y z
      obtain ⟨W,u,v,w,hu,hv⟩ := P.cofiltered y.2 z.2
      exact ⟨⟨W,w⟩,mono y ⟨W,w⟩ u hu,mono z ⟨W,w⟩ v hv⟩
    obtain ⟨d,hd⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F dir ne (fun y => (closed y).isCompact) closed
    apply Function.cantor_injective d
    intro s t he
    obtain ⟨W,u,v,w,hu,hv⟩ := P.cofiltered (a s) (a t)
    obtain ⟨n,hn⟩ := W.2.2.property.exists
    have eq : pos ⟨W,w⟩ s ⟨u,hu⟩ = pos ⟨W,w⟩ t ⟨v,hv⟩ := by
      apply hn
      by_contra h
      simp only [F, Set.mem_iInter, Set.mem_ofPred_eq] at hd
      exact hd ⟨W,w⟩ s t ⟨u,hu⟩ ⟨v,hv⟩ n h (congrFun he n)
    exact (u.property.1 0).symm.trans ((congrArg (l W) eq).trans (v.property.1 0))
  · let G : SmallCat := {
      Ob := Bool
      Hom := fun _ _ => ℤ
      id := fun _ => 0
      comp := fun g f => g + f
      id_comp := fun _ => zero_add _
      comp_id := fun _ => add_zero _
      comp_assoc := fun _ _ _ => add_assoc _ _ _ }
    have gc : IsConnectedCat G := ⟨⟨true⟩,fun _ _ => ⟨true,⟨(0 : ℤ)⟩,⟨(0 : ℤ)⟩⟩⟩
    have go : IsRightOre G := fun f g => ⟨true,g,f,add_comm (f : ℤ) g⟩
    let P : AtomicPoint G := {
      obj := fun _ => ℤ
      map := fun f x => (f : ℤ) + x
      map_id := fun x => zero_add x
      map_comp := fun g f x => add_assoc (g : ℤ) f x
      nonempty := ⟨true,⟨0⟩⟩
      cofiltered := fun x y => ⟨true,x,y,0,add_zero _,add_zero _⟩
      equalizer := fun {X _} f g x h => ⟨X,(0 : ℤ),x,
        congrArg (fun z : ℤ => z + 0) (add_right_cancel (show (f : ℤ) + x = g + x from h)),
        zero_add _⟩
      continuous := fun f y => ⟨y - (f : ℤ), (add_comm (f : ℤ) _).trans (sub_add_cancel _ _)⟩ }
    exact ⟨⟨G,gc,go,⟨true,false,show true ≠ false by decide⟩,⟨P⟩⟩,
      ⟨G,gc,go,⟨true,(1 : ℤ),one_ne_zero⟩,⟨P⟩⟩⟩
