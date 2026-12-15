import OMAStatements.S_mo_219659
import Mathlib

/-!
Intersect the reservoirs, then exchange the fixed prefixes of the two cones.
For variable trees only the initial list changes, preserving the last vertex.
Unique predecessors let us compare two paths by stripping their last edges.
-/

open OMA.S_mo_219659 in
theorem OMA.solution : type_of% @OMA.S_mo_219659.main := by
  have exchange {P : Type} (F : ForcingPoset P) (p q : P)
      (R : P → P → Prop)
      (lr : ∀ x, F.le x p → ∃ y, F.le y q ∧ R x y)
      (rl : ∀ y, F.le y q → ∃ x, F.le x p ∧ R x y)
      (uniq : ∀ x y z, R x y → R x z → y = z)
      (inj : ∀ x y z, R x z → R y z → x = y)
      (ord : ∀ x y z w, R x z → R y w → (F.le z w ↔ F.le x y)) :
      Nonempty (ConeIso F p q) := by
    choose f hf rf using lr
    choose g hg rg using rl
    exact ⟨⟨fun x => ⟨f x.1 x.2, hf x.1 x.2⟩, fun y => ⟨g y.1 y.2, hg y.1 y.2⟩,
      fun x => Subtype.ext (inj _ _ _ (rg _ (hf x.1 x.2)) (rf x.1 x.2)),
      fun y => Subtype.ext (uniq _ _ _ (rf _ (hg y.1 y.2)) (rg y.1 y.2)),
      fun x y => ord _ _ _ _ (rf x.1 x.2) (rf y.1 y.2)⟩⟩
  have reach {K : Type} (U : K → FilterOn K) (A : K → K → Prop)
      (q p : VarPrikryCond U A) (h : varPrikryLe U A q p) :
      Reachable A p.last q.last := by
    obtain ⟨s, hs, hv, _⟩ := h
    have app (a : K) (l t : List K) : lastOf a (l ++ t) = lastOf (lastOf a l) t := by
      induction l generalizing a with
      | nil => rfl
      | cons x l ih => exact ih x
    have e := congrArg (lastOf p.last) hs
    simp only [fullTrunk, app, lastOf] at e
    rw [e]
    have path (l : List K) (a : K) (f : List K → K → Prop)
        (sub : ∀ t x, f t x → A (lastOf a t) x) (v : ValidPath f l) :
        Reachable A a (lastOf a l) := by
      induction l generalizing a f with
      | nil => exact .refl _
      | cons x l ih =>
        exact .step (sub [] x v.1)
          (ih x (fun t => f (x :: t)) (fun t => sub (x :: t)) v.2)
    exact path s _ _ p.hsuc_sub hv
  have cmp (A : Nat → Nat → Prop) (h : ∀ i j x, A i x → A j x → i = j)
      (_ : ∀ i x, A i x → i < x) (i j k : Nat) (u : Reachable A i k)
      (v : Reachable A j k) : Reachable A i j ∨ Reachable A j i := by
    have peel (a b c : Nat) (e : A a b) (t : Reachable A c b) :
        c = b ∨ Reachable A c a := by
      induction t with
      | refl => exact .inl rfl
      | @step x y z xy _ ih =>
        right
        rcases ih e with rfl | hy
        · rw [h _ _ _ e xy]
          exact .refl _
        · exact .step xy hy
    have aux (a b : Nat) (t : Reachable A a b) :
        ∀ c, Reachable A c b → Reachable A a c ∨ Reachable A c a := by
      induction t with
      | refl => exact fun _ w => .inr w
      | @step x y z xy _ ih =>
        intro c w
        rcases ih c w with yc | cy
        · exact .inl (.step xy yc)
        rcases peel x y c xy cy with rfl | cx
        · exact .inl (.step xy (.refl _))
        · exact .inr cx
    exact aux i k u j v
  refine ⟨?_, ?_, ?_, reach, cmp, ?_⟩
  · rintro P F T hom down closed inv ⟨p,hp⟩ q
    apply closed
    intro r _
    obtain ⟨a,b,ha,hb,e⟩ := hom p r
    exact ⟨b,hb,(inv a b e).mp (down p a ha hp)⟩
  · intro K U
    let F : ForcingPoset (PrikryCond U) := ⟨prikryLe U,
      fun p => ⟨[], by simp, by simp, fun _ h => h⟩, by
        rintro x y z ⟨s,hs,vs,rs⟩ ⟨t,ht,vt,rt⟩
        refine ⟨t ++ s, by rw [hs,ht,List.append_assoc], ?_, fun a ha => rt a (rs a ha)⟩
        intro a ha
        exact (List.mem_append.mp ha).elim (vt a) (fun h => rt a (vs a h))⟩
    refine ⟨F, fun _ _ => Iff.rfl, ?_⟩
    intro p q
    let r := fun a => p.res a ∧ q.res a
    have hr : U.mem r := U.inter _ _ p.hres q.hres
    refine ⟨⟨p.stem,r,hr⟩, ⟨q.stem,r,hr⟩, ⟨[], by simp, by simp, fun _ h => h.1⟩,
      ⟨[], by simp, by simp, fun _ h => h.2⟩, ?_⟩
    apply exchange F _ _ (fun x y => ∃ s, x.stem = p.stem ++ s ∧
      y.stem = q.stem ++ s ∧ x.res = y.res)
    · rintro x ⟨s,h,v,t⟩
      exact ⟨⟨q.stem ++ s,x.res,x.hres⟩, ⟨s,rfl,v,t⟩, s,h,rfl,rfl⟩
    · rintro y ⟨s,h,v,t⟩
      exact ⟨⟨p.stem ++ s,y.res,y.hres⟩, ⟨s,rfl,v,t⟩, s,rfl,h,rfl⟩
    · rintro x ⟨y,b,hb⟩ ⟨z,c,hc⟩ ⟨s,h,rfl,rfl⟩ ⟨t,k,rfl,rfl⟩
      rw [List.append_cancel_left (h.symm.trans k)]
    · rintro ⟨x,b,hb⟩ ⟨y,c,hc⟩ z ⟨s,rfl,h,e⟩ ⟨t,rfl,k,d⟩
      dsimp at e d
      subst b c
      rw [List.append_cancel_left (h.symm.trans k)]
    · rintro x y z w ⟨s,hx,hz,e⟩ ⟨t,hy,hw,d⟩
      simp [F, prikryLe, hx, hy, hz, hw, e, d, List.append_assoc]
  · intro K U A
    have join (s t : List K) (f g : List K → K → Prop) (v : ValidPath f s)
        (w : ValidPath g t) (h : ∀ u x, g u x → f (s ++ u) x) :
        ValidPath f (s ++ t) := by
      induction s generalizing f with
      | nil =>
        clear v
        induction t generalizing f g with
        | nil => exact True.intro
        | cons a t ih =>
          exact ⟨h [] a w.1, ih (g := fun u => g (a :: u)) (f := fun u => f (a :: u))
            w.2 (fun u => h (a :: u))⟩
      | cons a s ih => exact ⟨v.1, ih (fun u => f (a :: u)) v.2 h⟩
    let F : ForcingPoset (VarPrikryCond U A) := ⟨varPrikryLe U A,
      fun p => ⟨[], by simp, True.intro, fun _ _ h => h⟩, by
        rintro x y z ⟨s,hs,vs,rs⟩ ⟨t,ht,vt,rt⟩
        refine ⟨t ++ s, by rw [hs,ht,List.append_assoc], join t s _ _ vt vs rt, ?_⟩
        intro u a ha
        rw [List.append_assoc]
        exact rt _ a (rs _ a ha)⟩
    refine ⟨F, fun _ _ => Iff.rfl, ?_⟩
    rintro ⟨p,a,f,hf,af⟩ ⟨q,b,g,hg,ag⟩ (e : a = b)
    subst b
    let base (l : List K) : VarPrikryCond U A :=
      ⟨l,a,fun u x => f u x ∧ g u x, fun u => (U _).inter _ _ (hf u) (hg u),
        fun u x h => af u x h.1⟩
    refine ⟨base p, base q, ⟨[], by simp [fullTrunk,base], True.intro, fun _ _ h => h.1⟩,
      ⟨[], by simp [fullTrunk,base], True.intro, fun _ _ h => h.2⟩, ?_⟩
    have splitInit (l : List K) (x : VarPrikryCond U A) (s : List K)
        (h : fullTrunk x = fullTrunk (base l) ++ s) :
        ∃ t, x.init = l ++ t ∧ t ++ [x.last] = a :: s := by
      change x.init ++ [x.last] = l ++ [a] ++ s at h
      rw [List.append_assoc, List.singleton_append] at h
      induction l generalizing x with
      | nil => exact ⟨x.init,rfl,h⟩
      | cons i l ih =>
        rcases x with ⟨(_|⟨j,r⟩),b,k,m,d⟩
        · have := congrArg List.length h
          simp at this
        · simp only [List.cons_append,List.cons.injEq] at h
          obtain ⟨t,u,v⟩ := ih ⟨r,b,k,m,d⟩ h.2
          exact ⟨t, congrArg₂ List.cons h.1 u,v⟩
    apply exchange F _ _ (fun x y => ∃ t, x.init = p ++ t ∧
      y.init = q ++ t ∧ x.last = y.last ∧ x.suc = y.suc)
    · rintro x ⟨s,h,v,d⟩
      obtain ⟨t,u,w⟩ := splitInit p x s h
      exact ⟨{x with init := q ++ t}, ⟨s, by simp [fullTrunk,base,w],v,d⟩,t,u,rfl,rfl,rfl⟩
    · rintro y ⟨s,h,v,d⟩
      obtain ⟨t,u,w⟩ := splitInit q y s h
      exact ⟨{y with init := p ++ t}, ⟨s, by simp [fullTrunk,base,w],v,d⟩,t,rfl,u,rfl,rfl⟩
    · rintro x ⟨y,b,k,m,d⟩ ⟨z,c,j,n,o⟩ ⟨s,h,rfl,rfl,rfl⟩ ⟨t,l,rfl,rfl,rfl⟩
      rw [List.append_cancel_left (h.symm.trans l)]
    · rintro ⟨x,b,k,m,d⟩ ⟨y,c,j,n,o⟩ z ⟨s,rfl,h,e,i⟩ ⟨t,rfl,l,u,v⟩
      dsimp at e i u v
      subst b c k j
      rw [List.append_cancel_left (h.symm.trans l)]
    · rintro x y z w ⟨s,hx,hz,e,i⟩ ⟨t,hy,hw,d,j⟩
      simp [F, varPrikryLe, fullTrunk, hx, hy, hz, hw, e, d, i, j, List.append_assoc]
  · rintro U p q hp hq ⟨x,y,hx,hy,e⟩
    have u := reach _ _ _ _ hx
    have v := reach _ _ _ _ hy
    rw [hp,e] at u
    rw [hq] at v
    let A := fun i x : Nat => x = 2 * i + 2
    have big (i j : Nat) (h : Reachable A i j) : i = j ∨ 2 ≤ j := by
      induction h with
      | refl => exact .inl rfl
      | step ha _ ih => unfold A at ha; omega
    rcases cmp A (by unfold A; intros; omega) (by unfold A; intros; omega) _ _ _ u v with h | h
    · have := big _ _ h
      omega
    · have := big _ _ h
      omega
