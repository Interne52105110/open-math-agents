import OMAStatements.S_mo_311019
import Mathlib

/-!
Lift dense sets through projections and build descending decisions by recursion.
-/

open OMA.S_mo_311019 in
theorem OMA.solution : type_of% @OMA.S_mo_311019.main := by
  classical
  have dist (P : ForcingPoset) (hc : IsCountablyClosed P) : IsCountablyDistributive P := by
    intro D hd p
    choose step hs using fun n => (hd n).1
    let f : ℕ → P.P := Nat.rec (motive := fun _ => P.P) p step
    obtain ⟨q,hq⟩ := hc f (fun n => (hs n (f n)).1)
    exact ⟨q,hq 0,fun n => (hd n).2 (hq (n+1)) (hs n (f n)).2⟩
  let C := colPoset (Nat → Bool)
  have nd : ¬ IsCountablyDistributive C := by
    intro hd
    let D := fun n (p : List (Nat → Bool)) => n ≤ p.length
    have dd (n : ℕ) : IsDenseOpen C (D n) := by
      constructor
      · intro p
        change List (ℕ → Bool) at p
        exact ⟨(p : List (ℕ → Bool)) ++ List.replicate n (fun _ : ℕ => false), ⟨List.replicate n (fun _ : ℕ => false),rfl⟩, by simp [D]⟩
      · rintro p _ ⟨r,rfl⟩ h
        change n ≤ List.length p at h
        change n ≤ List.length (List.append p r)
        have aux (a b : List (ℕ → Bool)) : a.length ≤ (a ++ b).length := by simp
        exact h.trans (aux p r)
    obtain ⟨q,_,h⟩ := hd D dd []
    exact Nat.not_succ_le_self (q : List (ℕ → Bool)).length (h ((q : List (ℕ → Bool)).length+1))
  refine ⟨?_, ⟨?_,?_⟩, ?_, ?_, nd, fun h => nd (dist C h)⟩
  · intro P Q π
    constructor
    · intro H hh
      obtain ⟨⟨ht,hu,hd⟩,hg⟩ := hh
      have mem (p) (hp : H p) : projFilter π H (π.proj p) := ⟨p,hp,Q.le_refl _⟩
      refine ⟨⟨⟨⟨_,ht,Q.le_top _⟩,?_,?_⟩,?_⟩,?_⟩
      · rintro _ _ ⟨p,hp,h⟩ l
        exact ⟨p,hp,Q.le_trans h l⟩
      · rintro _ _ ⟨p,hp,h⟩ ⟨q,hq,l⟩
        obtain ⟨r,hr,a,b⟩ := hd hp hq
        exact ⟨_,mem r hr,Q.le_trans (π.mono a) h,Q.le_trans (π.mono b) l⟩
      · rintro q D ⟨p,hp,h⟩ d
        have aux : IsDenseBelow P p (fun r => ∃ s, D s ∧ Q.le (π.proj r) s) := by
          intro r l
          obtain ⟨s,a,b⟩ := d _ (Q.le_trans (π.mono l) h)
          obtain ⟨t,c,e⟩ := π.lift r s a
          exact ⟨t,c,s,b,e⟩
        obtain ⟨r,hr,s,a,b⟩ := hg p _ hp aux
        exact ⟨s,⟨r,hr,b⟩,a⟩
      · intro _
        refine ⟨ht,fun h l => hu h l,?_⟩
        intro p q hp hq
        obtain ⟨r,hr,a,b⟩ := hd hp hq
        exact ⟨⟨r,mem r hr⟩,hr,a,b⟩
    · intro G hg H hh
      let R := QuotientPoset π G hg.1.1
      refine ⟨⟨⟨_,hh.1.1⟩,?_,?_⟩,?_⟩
      · rintro p q ⟨a,b⟩ l
        exact ⟨hg.1.2.1 a (π.mono l),hh.1.2.1 b l⟩
      · rintro p q ⟨a,b⟩ ⟨c,d⟩
        obtain ⟨r,h,u,v⟩ := hh.1.2.2 b d
        exact ⟨r.1,⟨r.2,h⟩,u,v⟩
      · rintro p D ⟨a,b⟩ d
        have aux : IsDenseBelow R ⟨p,a⟩ (fun x => D x.1) := by
          intro x hx
          let E := fun q => ∃ r, P.le r x.1 ∧ D r ∧ π.proj r = q
          have de : IsDenseBelow Q (π.proj x.1) E := by
            intro q l
            obtain ⟨r,u,v⟩ := π.lift _ _ l
            obtain ⟨s,w,z⟩ := d r (P.le_trans u hx)
            exact ⟨_,Q.le_trans (π.mono w) v,s,P.le_trans w u,z,rfl⟩
          obtain ⟨_,h,r,u,v,rfl⟩ := hg.2 _ _ x.2 de
          exact ⟨⟨r,h⟩,u,v⟩
        obtain ⟨r,u,v⟩ := hh.2 _ _ b aux
        exact ⟨r.1,⟨r.2,u⟩,v⟩
  · intro a b hab Q
    refine ⟨⟨fun p i => p ⟨i.val,by omega⟩,fun h i => h _,rfl,?_⟩,fun _ _ => rfl⟩
    intro p q h
    let r : ∀ i, (Q i).P := fun i => if hi : i.val < a then q ⟨i.val,hi⟩ else p i
    refine ⟨r,?_,?_⟩
    · intro i
      unfold r
      split
      · exact h ⟨i.val,by assumption⟩
      · exact (Q i).le_refl _
    · intro i
      simp only [r, dif_pos i.isLt]
      exact (Q _).le_refl _
  · intro P k I τ ht p
    have aux (s : Finset (Fin k)) : ∃ q, P.le q p ∧ ∀ i ∈ s, ∃ x, τ i x q := by
      induction s using Finset.induction_on with
      | empty => exact ⟨p,P.le_refl _,by simp⟩
      | @insert i s _ ih =>
        obtain ⟨q,hq,h⟩ := ih
        obtain ⟨r,hr,x,hx⟩ := (ht i).1.1 q
        refine ⟨r,P.le_trans hr hq,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | l
        · exact ⟨x,hx⟩
        obtain ⟨y,hy⟩ := h j l
        exact ⟨y,(ht j).2 hr hy⟩
    obtain ⟨q,hq,h⟩ := aux Finset.univ
    exact ⟨q,hq,Classical.skolem.mp (fun i => h i (Finset.mem_univ _))⟩
  · intro P hc
    refine ⟨dist P hc,?_⟩
    intro I τ ht p
    obtain ⟨q,hq,h⟩ := dist P hc (fun i q => ∃ x, τ i x q) (fun i => (ht i).1) p
    exact ⟨q,hq,Classical.skolem.mp h⟩
  · intro g
    constructor
    · intro p
      change List (ℕ → Bool) at p
      let x := fun n => !(g n n)
      refine ⟨(p : List (ℕ → Bool)) ++ [x],⟨[x],rfl⟩,(p : List (ℕ → Bool)).length,x,by simp,?_⟩
      intro m h
      have e := congrFun h m
      change g m m = (!(g m m)) at e
      cases hval : g m m <;> simp [hval] at e
    · rintro p _ ⟨r,rfl⟩ ⟨k,x,h,hx⟩
      exact ⟨k,x,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h],hx⟩
