import OMAStatements.S_mo_297096
import Mathlib

/-!
Regularity bounds each range, so pairing combines the local enumerations.
Below omega use finite tuples of naturals and bound each finite range by its maximum.
-/

open OMA.S_mo_297096 in
theorem OMA.solution : type_of% @OMA.S_mo_297096.main := by
  classical
  have equiv (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (k : O.Ord)
      (reg : IsRegularIn O M k) (p : PairingOn O k) :
      KappaLtKappaEq O M k ↔ BoundedExpLe O M k := by
    constructor
    · rintro ⟨e,he⟩ t a ht ha
      exact ⟨e,fun g hg h => he t ht g hg fun x hx => O.lt_trans (h x hx) ha⟩
    · intro h
      unfold BoundedExpLe at h
      choose! e he using h
      refine ⟨fun i => e (p.fst i) (p.fst (p.snd i)) (p.snd (p.snd i)), ?_⟩
      intro t ht g hg hlt
      have bound : ∃ a, O.lt a k ∧ ∀ x, O.lt x t → O.lt (g x) a := by
        by_contra hn
        apply reg.2 t ht
        refine ⟨g,hg,hlt,?_⟩
        intro y hy
        by_contra hh
        exact hn ⟨y,hy,fun x hx => by
          by_contra hxy
          exact hh ⟨x,hx,hxy⟩⟩
      obtain ⟨a,ha,ga⟩ := bound
      obtain ⟨i,hi,ei⟩ := he t a ht ha g hg ga
      have hai := p.pair_lt ha hi
      refine ⟨_,p.pair_lt ht hai,?_⟩
      dsimp only
      rw [p.fst_pair ht hai, p.snd_pair ht hai, p.fst_pair ha hi, p.snd_pair ha hi]
      exact ei
  have enum (M : (omegaPlusOmega.Ord → omegaPlusOmega.Ord) → Prop) :
      KappaLtKappaEq omegaPlusOmega M (.inr 0) := by
    have : Nonempty (Σ n : ℕ, Fin n → ℕ) := ⟨⟨0,fun _ => 0⟩⟩
    obtain ⟨d,hd⟩ := exists_surjective_nat (Σ n : ℕ, Fin n → ℕ)
    let val : ℕ ⊕ ℕ → ℕ := Sum.elim id id
    refine ⟨fun i x => Sum.inl (if h : val x < (d (val i)).1 then
      (d (val i)).2 ⟨val x,h⟩ else 0), ?_⟩
    rintro (n|n) ht g _ hg
    · obtain ⟨m,hm⟩ := hd ⟨n,fun i => val (g (.inl i.val))⟩
      refine ⟨.inl m, trivial, ?_⟩
      rintro (j|j) hj
      · change j < n at hj
        have h := hg (.inl j) hj
        change Sum.inl (if h : j < (d m).1 then (d m).2 ⟨j,h⟩ else 0) = g (.inl j)
        rw [hm]
        change Sum.inl (if _h : j < n then val (g (.inl j)) else 0) = g (.inl j)
        rw [dif_pos hj]
        cases hx : g (.inl j) with
        | inl a => rfl
        | inr a => rw [hx] at h; exact False.elim (Nat.not_lt_zero a h)
      · exact False.elim hj
    · exact False.elim (Nat.not_lt_zero _ ht)
  have reg : IsRegularIn omegaPlusOmega (fun _ => True) (.inr 0) := by
    have nc : ∀ t, omegaPlusOmega.lt t (.inr 0) →
        ¬ IsCofinalMap omegaPlusOmega (fun _ => True) t (.inr 0) := by
      rintro (n|n) ht ⟨g,_,hg,hc⟩
      · let val : ℕ ⊕ ℕ → ℕ := Sum.elim id id
        let a := (Finset.range n).sup (fun i => val (g (.inl i)))
        obtain ⟨x,hx,he⟩ := hc (.inl (a+1)) trivial
        rcases x with j|j
        · have e := hg (.inl j) hx
          have b : val (g (.inl j)) ≤ a :=
            Finset.le_sup (f := fun i => val (g (.inl i))) (Finset.mem_range.mpr hx)
          apply he
          cases h : g (.inl j) with
          | inl m =>
            rw [h] at b
            exact Nat.lt_succ_of_le b
          | inr m =>
            rw [h] at e
            exact False.elim (Nat.not_lt_zero m e)
        · exact False.elim hx
      · exact False.elim (Nat.not_lt_zero n ht)
    refine ⟨⟨trivial, ?_⟩,nc⟩
    rintro t ht ⟨f,_,hf⟩
    apply nc t ht
    let g : ℕ ⊕ ℕ → ℕ ⊕ ℕ := fun x => Sum.inl (Sum.elim id id (f x))
    refine ⟨g,trivial,fun _ _ => trivial,?_⟩
    intro y hy
    obtain ⟨x,hx,e⟩ := hf y hy
    refine ⟨x,hx,?_⟩
    unfold g
    rw [e]
    rcases y with m|m
    · exact Nat.lt_irrefl m
    · exact False.elim (Nat.not_lt_zero _ hy)
  refine ⟨⟨fun _ _ _ _ h => h.1, equiv⟩, ?_, ⟨?_, ?_⟩,
    fun M h => ⟨h, enum M⟩, ⟨⟨⟨by exact Nat.zero_lt_succ _,reg.1,?_⟩,reg⟩,enum _⟩, ?_⟩
  · intro O M N k l sub h sur
    have card : IsCardIn O N k := by
      refine ⟨h.2.1.1, ?_⟩
      rintro a ha ⟨f,hf,e⟩
      exact h.2.1.2 a ha ⟨f,sub f hf,e⟩
    have fake : IsFakeWitness O N k l := by
      refine ⟨⟨h.1.1,card,sur⟩,card,?_⟩
      rintro t ht ⟨f,hf,e⟩
      exact h.2.2 t ht ⟨f,sub f hf,e⟩
    exact ⟨fake,fun p b => ⟨fake,(equiv O N k fake.2 p).mpr b⟩⟩
  · intro O V M m l k sub s sing h
    rcases O.lt_trichotomy k m with e|rfl|e
    · obtain ⟨f,hf,a⟩ := h.1.2.2 m e s.2.1
      exact False.elim (s.2.2.1.2 k e ⟨f,sub f hf,a⟩)
    · obtain ⟨t,ht,c⟩ := sing.2
      exact Or.inl ⟨rfl,t,ht,c,h.2.2 t ht⟩
    · exact Or.inr ⟨e,h.1.1,s.2.2.2 k e h.1.1,h.2.1.2 m e⟩
  · rintro O V M m l sub s ⟨t,ht,c⟩ sur k
    have no : ¬ IsFakeWitness O M k l := by
      intro h
      rcases O.lt_trichotomy k m with e|rfl|e
      · obtain ⟨f,hf,a⟩ := h.1.2.2 m e s.2.1
        exact s.2.2.1.2 k e ⟨f,sub f hf,a⟩
      · exact h.2.2 t ht c
      · exact h.2.1.2 m e (sur k e h.1.1)
    exact ⟨no,fun h => no h.1⟩
  · rintro (n|n) hn hn'
    · exact False.elim hn
    · change 0 < n at hn
      change n < 2 at hn'
      have : n = 1 := by omega
      subst n
      refine ⟨fun x => match x with
        | .inl 0 => .inr 0
        | .inl (m+1) => .inl m
        | .inr _ => .inl 0, trivial, ?_⟩
      rintro (m|m) hm
      · exact ⟨.inl (m+1),trivial,rfl⟩
      · change m < 1 at hm
        have : m = 0 := by omega
        subst m
        exact ⟨.inl 0,trivial,rfl⟩
  · rintro O M k l hs h ⟨t,ht,no⟩ ⟨_,e,he⟩
    apply no
    refine ⟨e,fun g hg b => he t ht g hg ?_⟩
    intro x hx
    rcases b x hx with a|a
    · exact a.symm ▸ h.2.1.1
    · rw [a]
      exact hs
