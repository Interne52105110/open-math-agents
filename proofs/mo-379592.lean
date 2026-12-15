import OMAStatements.S_mo_379592
import Mathlib

/-!
Restrict and extend filters directly. Exclude colors successively using intersections.
For products, take the two directed lower bounds independently.
-/

open OMA.S_mo_379592 in
theorem OMA.solution : type_of% @OMA.S_mo_379592.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro K I U M ⟨⟨⟨u,z,up,cap⟩,alt⟩,cu,np⟩ ⟨m,neg,inter⟩ cm
    refine ⟨⟨⟨fun _ h => h.1, ⟨m,u⟩, fun h => z h.2,
      fun A B h b ab => ⟨b,up A B h.2 ab⟩,
      fun A B a b => ⟨inter A B a.1 b.1,cap A B a.2 b.2⟩⟩, ?_⟩,
      fun f h => ⟨cm f (fun i => (h i).1),cu f (fun i => (h i).2)⟩,
      fun x h => np x h.2⟩
    intro A a
    exact (alt A).imp (fun h => ⟨a,h⟩) (fun h => ⟨neg A a,h⟩)
  · rintro K I M U allM ⟨⟨_,u,z,up,cap⟩,alt⟩ cu np
    exact ⟨⟨⟨u,z,fun A B a => up A B a (allM B),cap⟩,fun A => alt A (allM A)⟩,cu,np⟩
  · rintro K F S T ⟨u,_,up,cap⟩ cov dis ns nt
    have extF (X Y : K → Prop) (h : ∀ x, X x ∨ Y x) (ny : ¬ F Y) :
        IsFilter (FilterExt F X) := by
      refine ⟨⟨_,u,fun _ _ _ => trivial⟩, ?_, ?_, ?_⟩
      · rintro ⟨A,a,p⟩
        exact ny (up A Y a (fun x ax => (h x).resolve_left (p x ax)))
      · rintro A B ⟨C,c,p⟩ ab
        exact ⟨C,c,fun x cx hx => ab x (p x cx hx)⟩
      · rintro A B ⟨C,c,p⟩ ⟨D,d,q⟩
        exact ⟨_,cap C D c d,fun x hx xx => ⟨p x hx.1 xx,q x hx.2 xx⟩⟩
    refine ⟨extF S T cov nt,extF T S (fun x => (cov x).symm) ns,
      fun A a => ⟨A,a,fun _ ax _ => ax⟩,fun A a => ⟨A,a,fun _ ax _ => ax⟩,
      ⟨_,u,fun _ _ h => h⟩,⟨_,u,fun _ _ h => h⟩,?_⟩
    rintro G ⟨_,z,g,i⟩ s t
    exact z (g _ _ (i S T s t) dis)
  · rintro K U n c ⟨⟨u,z,up,cap⟩,alt⟩ bound
    by_contra hn
    have aux (m : ℕ) (hm : m ≤ n) : U (fun x => m ≤ c x) := by
      induction m with
      | zero => exact up _ _ u (fun _ _ => Nat.zero_le _)
      | succ m ih =>
        have a := (alt (fun x => c x = m)).resolve_left (fun h => hn ⟨m,hm,h⟩)
        apply up _ _ (cap _ _ (ih (by omega)) a)
        rintro x ⟨l,r⟩
        exact Nat.lt_of_le_of_ne l (Ne.symm r)
    exact z (up _ _ (aux n le_rfl) (fun x h => Nat.not_le.mpr (bound x) h))
  · intro P Q L R l r
    constructor
    · rintro G ⟨⟨⟨p,q⟩,h⟩,up,dir⟩
      refine ⟨⟨⟨p,q,h⟩,?_,?_⟩,⟨⟨q,p,h⟩,?_,?_⟩⟩
      · rintro a b ⟨x,hx⟩ ab
        exact ⟨x,up _ _ hx ⟨ab,r x⟩⟩
      · rintro a b ⟨x,hx⟩ ⟨y,hy⟩
        obtain ⟨z,hz,ha,hb⟩ := dir _ _ hx hy
        exact ⟨z.1,⟨z.2,hz⟩,ha.1,hb.1⟩
      · rintro a b ⟨x,hx⟩ ab
        exact ⟨x,up _ _ hx ⟨l x,ab⟩⟩
      · rintro a b ⟨x,hx⟩ ⟨y,hy⟩
        obtain ⟨z,hz,ha,hb⟩ := dir _ _ hx hy
        exact ⟨z.2,⟨z.1,hz⟩,ha.2,hb.2⟩
    · rintro A B ⟨⟨p,a⟩,u,d⟩ ⟨⟨q,b⟩,v,e⟩
      refine ⟨⟨⟨(p,q),a,b⟩,fun _ _ h k => ⟨u _ _ h.1 k.1,v _ _ h.2 k.2⟩,?_⟩,?_⟩
      · intro x y hx hy
        obtain ⟨s,hs,sx,sy⟩ := d _ _ hx.1 hy.1
        obtain ⟨t,ht,tx,ty⟩ := e _ _ hx.2 hy.2
        exact ⟨(s,t),⟨hs,ht⟩,⟨sx,tx⟩,sy,ty⟩
      · intro D
        exact ⟨fun ⟨x,hx,k⟩ => ⟨(x,q),⟨hx,b⟩,k⟩,fun ⟨x,hx,k⟩ => ⟨x.1,hx.1,k⟩⟩
