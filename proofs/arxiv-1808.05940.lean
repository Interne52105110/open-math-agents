import OMAStatements.S_arxiv_1808_05940
import Mathlib

/-!
An induced embedding gives a minor by deleting unused vertices. Track an
apex through contractions by deleting the merged vertex if necessary.
Equal-order minors admit edge-preserving bijections. Finally, two disjoint
induced nonplanar graphs survive any single vertex deletion on at least one side.
-/

open OMA.S_arxiv_1808_05940 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05940.main := by
  classical
  have planar {H G : FinGraph} (m : IsMinor H G) (p : IsPlanar G) : IsPlanar H :=
    ⟨fun h => p.1 (.trans h m), fun h => p.2 (.trans h m)⟩
  have avoid {n} (v : Fin n) (i : Fin (n-1)) : skipIdx v i ≠ v := by
    unfold skipIdx
    split <;> intro h <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
  have inj {n} (v : Fin n) : Function.Injective (skipIdx v) := by
    intro i j h
    unfold skipIdx at h
    split at h <;> split at h <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
  have pre {n} (v x : Fin n) (h : x ≠ v) : ∃ i, skipIdx v i = x := by
    by_cases e : x.val < v.val
    · exact ⟨⟨x.val, by omega⟩, by simp [skipIdx, e]⟩
    · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
      have he : ¬ x.val - 1 < v.val := by omega
      simp [skipIdx, he, Fin.ext_iff]
      omega
  have liftSkip {m n} (v : Fin n) (f : Fin m → Fin n) (hf : Function.Injective f)
      (ha : ∀ i, f i ≠ v) :
      ∃ g : Fin m → Fin (n-1), Function.Injective g ∧ ∀ i, skipIdx v (g i) = f i := by
    choose g hg using fun i => pre v (f i) (ha i)
    exact ⟨g, fun i j h => hf ((hg i).symm.trans ((congrArg _ h).trans (hg j))), hg⟩
  have embed {H G : FinGraph} (f : Fin H.n → Fin G.n) (hf : Function.Injective f)
      (e : ∀ i j, H.adj i j = G.adj (f i) (f j)) : IsMinor H G := by
    suffices ∀ n (B : FinGraph), B.n = n → ∀ g : Fin H.n → Fin B.n,
        Function.Injective g → (∀ i j, H.adj i j = B.adj (g i) (g j)) → IsMinor H B from
      this G.n G rfl f hf e
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B hn g hg he
      by_cases hs : Function.Surjective g
      · let b := Equiv.ofBijective g ⟨hg, hs⟩
        exact .iso ⟨g, b.symm, b.symm_apply_apply, b.apply_symm_apply, he⟩
      · unfold Function.Surjective at hs
        push Not at hs
        obtain ⟨v, hv⟩ := hs
        obtain ⟨t, ht, et⟩ := liftSkip v g hg hv
        refine .trans (ih (B.n-1) (by rw [← hn]; exact Nat.sub_lt (Nat.zero_lt_of_lt v.isLt) Nat.one_pos) (delVertex B v) rfl t ht ?_) (.delVertex v)
        intro i j
        change H.adj i j = B.adj (skipIdx v (t i)) (skipIdx v (t j))
        rw [et, et, he]
  have subdel {H G : FinGraph} (v : Fin G.n) (f : Fin H.n → Fin G.n)
      (hf : Function.Injective f) (ha : ∀ i, f i ≠ v)
      (e : ∀ i j, H.adj i j = G.adj (f i) (f j)) : IsMinor H (delVertex G v) := by
    obtain ⟨g,hg,eg⟩ := liftSkip v f hf ha
    refine embed g hg ?_
    intro i j
    change H.adj i j = G.adj (skipIdx v (g i)) (skipIdx v (g j))
    rw [eg, eg, e]
  have inducedApex {H G : FinGraph} (f : Fin H.n → Fin G.n) (hf : Function.Injective f)
      (e : ∀ i j, H.adj i j = G.adj (f i) (f j)) (a : IsApex G) : IsApex H := by
    rcases a with p | ⟨v,p⟩
    · exact .inl (planar (embed f hf e) p)
    by_cases h : ∃ i, f i = v
    · obtain ⟨i,rfl⟩ := h
      exact .inr ⟨i, planar (subdel (f i) (f ∘ skipIdx i) (hf.comp (inj i))
        (fun j h => avoid i j (hf h)) (fun _ _ => e _ _)) p⟩
    · exact .inl (planar (subdel v f hf (fun i hi => h ⟨i,hi⟩) e) p)
  have branch {P Q : Prop} [Decidable P] [Decidable Q] {a b c d : Bool}
      (h : P ↔ Q) (ha : a = c) (hb : b = d) :
      (if P then a else b) = (if Q then c else d) := by
    by_cases p : P
    · rw [if_pos p, if_pos (h.mp p), ha]
    · rw [if_neg p, if_neg (mt h.mpr p), hb]
  have apex {H G : FinGraph} (m : IsMinor H G) : IsApex G → IsApex H := by
    induction m with
    | iso h =>
      obtain ⟨f,g,hg,_,e⟩ := h
      exact inducedApex f (Function.LeftInverse.injective hg) e
    | delVertex v => exact inducedApex (skipIdx v) (inj v) (fun _ _ => rfl)
    | trans _ _ i j => exact i ∘ j
    | @delEdge G u v =>
      rintro (p | ⟨w,p⟩)
      · exact .inl (planar (.delEdge u v) p)
      refine .inr ⟨w, ?_⟩
      by_cases b : u = w ∨ v = w
      · refine planar (embed (G := delVertex G w) id Function.injective_id ?_) p
        intro i j
        simp only [delVertex, delEdge]
        split
        · next h =>
          exfalso
          rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
          · exact b.elim (fun e => avoid w i (hi.trans e)) (fun e => avoid w j (hj.trans e))
          · exact b.elim (fun e => avoid w j (hj.trans e)) (fun e => avoid w i (hi.trans e))
        · rfl
      obtain ⟨s,hs⟩ := pre w u (fun h => b (.inl h))
      obtain ⟨t,ht⟩ := pre w v (fun h => b (.inr h))
      refine planar (embed (G := delEdge (delVertex G w) s t) id Function.injective_id ?_)
        (planar (.delEdge (G := delVertex G w) s t) p)
      intro i j
      dsimp only [delVertex, delEdge]
      have eqs (k) : skipIdx w k = u ↔ k = s := by rw [← hs, (inj w).eq_iff]
      have eqt (k) : skipIdx w k = v ↔ k = t := by rw [← ht, (inj w).eq_iff]
      exact branch (or_congr (and_congr (eqs i) (eqt j)) (and_congr (eqt i) (eqs j))) rfl rfl
    | @contractEdge G u v huv =>
      rintro (p | ⟨w,p⟩)
      · exact .inl (planar (.contractEdge u v huv) p)
      have uv : u ≠ v := by
        intro h
        rw [h, G.irrefl] at huv
        contradiction
      obtain ⟨s,hs⟩ := pre v u uv
      by_cases b : u = w ∨ v = w
      · refine .inr ⟨s, planar (subdel w (skipIdx v ∘ skipIdx s)
          ((inj v).comp (inj s)) ?_ ?_) p⟩
        · intro i
          rcases b with rfl | rfl
          · exact fun h => avoid s i (inj v (h.trans hs.symm))
          · exact avoid v _
        · intro i j
          by_cases h : i = j
          · subst j
            rw [FinGraph.irrefl, G.irrefl]
          have ne (k) : skipIdx v (skipIdx s k) ≠ u :=
            fun h => avoid s k (inj v (h.trans hs.symm))
          have neq : skipIdx s i ≠ skipIdx s j := (inj s).ne h
          dsimp only [delVertex, contractEdge]
          rw [if_neg neq, if_neg (ne i), if_neg (ne j)]
          rfl
      obtain ⟨a,ha⟩ := pre w u (fun h => b (.inl h))
      obtain ⟨c,hc⟩ := pre w v (fun h => b (.inr h))
      obtain ⟨r,hr⟩ := pre v w (fun h => b (.inr h.symm))
      obtain ⟨f,hf,ef⟩ := liftSkip w (skipIdx v ∘ skipIdx r) ((inj v).comp (inj r))
        (fun i h => avoid r i (inj v (h.trans hr.symm)))
      obtain ⟨g,hg,eg⟩ := liftSkip c f hf (fun i h => avoid v (skipIdx r i)
        ((ef i).symm.trans ((congrArg _ h).trans hc)))
      have edge : (delVertex G w).adj a c = true := by simp [delVertex, ha, hc, huv]
      refine .inr ⟨r, planar (embed (G := contractEdge (delVertex G w) a c) g hg ?_)
        (planar (.contractEdge (G := delVertex G w) a c edge) p)⟩
      intro i j
      have test (k) : f k = a ↔ skipIdx v (skipIdx r k) = u := by
        rw [← (inj w).eq_iff, ef, ha, Function.comp_apply]
      have eqg (k) : skipIdx w (f k) = skipIdx v (skipIdx r k) := ef k
      dsimp only [delVertex, contractEdge]
      have te (k) : skipIdx v (skipIdx r k) = u ↔ skipIdx c (g k) = a := by
        rw [eg, test]
      have eqk (k) : skipIdx w (skipIdx c (g k)) = skipIdx v (skipIdx r k) :=
        (congrArg (skipIdx w) (eg k)).trans (eqg k)
      refine branch ((inj r).eq_iff.trans hg.eq_iff.symm) rfl
        (branch (te i) ?_ (branch (te j) ?_ ?_))
      · exact congrArg₂ Bool.or (congrArg₂ G.adj ha.symm (eqk j).symm)
          (congrArg₂ G.adj hc.symm (eqk j).symm)
      · exact congrArg₂ Bool.or (congrArg₂ G.adj (eqk i).symm ha.symm)
          (congrArg₂ G.adj (eqk i).symm hc.symm)
      · exact congrArg₂ G.adj (eqk i).symm (eqk j).symm
  clear inducedApex branch liftSkip avoid
  have size {H G : FinGraph} (m : IsMinor H G) :
      H.n ≤ G.n ∧ (H.n = G.n → ∃ e : Fin H.n ≃ Fin G.n,
        ∀ i j, H.adj i j = true → G.adj (e i) (e j) = true) := by
    induction m with
    | iso h =>
      obtain ⟨f,g,hg,hf,e⟩ := h
      let b := Equiv.mk f g hg hf
      exact ⟨le_of_eq (by simpa using Fintype.card_congr b),
        fun _ => ⟨b, fun i j h => (e i j).symm.trans h⟩⟩
    | delVertex v =>
      simp only [delVertex]
      constructor
      · exact Nat.sub_le _ _
      · intro h; exact (Nat.ne_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt v.isLt) Nat.one_pos) h).elim
    | contractEdge u v _ =>
      simp only [contractEdge]
      constructor
      · exact Nat.sub_le _ _
      · intro h; exact (Nat.ne_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt v.isLt) Nat.one_pos) h).elim
    | delEdge u v =>
      refine ⟨le_rfl, fun _ => ⟨Equiv.refl _, ?_⟩⟩
      intro i j h
      simp only [delEdge] at h
      split at h
      · contradiction
      · exact h
    | trans _ _ i j =>
      refine ⟨i.1.trans j.1, fun h => ?_⟩
      have hi := i.1
      have hj := j.1
      obtain ⟨e,he⟩ := i.2 (by omega)
      obtain ⟨f,hf⟩ := j.2 (by omega)
      exact ⟨e.trans f, fun a b ha => hf _ _ (he a b ha)⟩
  have count (G : FinGraph) :
      twiceEdgeCount G = ∑ i, ∑ j, (if G.adj i j then 1 else 0 : ℕ) := by
    clear planar inj pre embed subdel apex size
    have un (n) : (List.finRange n).toFinset = Finset.univ := by ext; simp
    have aux (p : Fin G.n → Bool) (l : List (Fin G.n)) :
        (l.filter p).length = (l.map (fun j => (if p j then 1 else 0 : ℕ))).sum := by
      induction l with
      | nil => rfl
      | cons a l ih => cases h : p a <;> simp [h, ih, Nat.add_comm]
    unfold twiceEdgeCount countFin
    simp_rw [aux, ← List.sum_toFinset _ (List.nodup_finRange _), un]
  have edges {H G : FinGraph} (m : IsMinor H G) (h : H.n = G.n) :
      twiceEdgeCount H ≤ twiceEdgeCount G := by
    clear planar inj pre embed subdel apex
    obtain ⟨e,he⟩ := (size m).2 h
    rw [count, count, ← Equiv.sum_comp e (fun i => ∑ j, (if G.adj i j then 1 else 0 : ℕ))]
    apply Finset.sum_le_sum
    intro i _
    rw [← Equiv.sum_comp e (fun j => (if G.adj (e i) j then 1 else 0 : ℕ))]
    apply Finset.sum_le_sum
    intro j _
    by_cases b : H.adj i j = true
    · simp [b, he i j b]
    · simp [b]
  have small (G : FinGraph) (h : G.n < 5) : IsPlanar G := by
    constructor <;> intro m
    · have h' : 5 ≤ G.n := (size m).1
      omega
    · have h' : 6 ≤ G.n := (size m).1
      omega
  have five (G : FinGraph) (h : G.n = 5) (i j : Fin G.n) (ne : i ≠ j)
      (b : G.adj i j = false) : IsPlanar G := by
    constructor
    · intro m
      obtain ⟨e,he⟩ := (size m).2 h.symm
      obtain ⟨x,rfl⟩ := e.surjective i
      obtain ⟨y,rfl⟩ := e.surjective j
      have nxy : x ≠ y := fun h => ne (congrArg e h)
      have hh := he x y (by simp only [completeGraph, decide_eq_true_eq]; exact nxy)
      rw [b] at hh
      contradiction
    · intro m
      have h' : 6 ≤ G.n := (size m).1
      omega
  have six : IsMinorMinimalNonApex (completeGraph 6) := by
    clear planar subdel apex size count edges
    have k (i : Fin 6) : IsMinor (completeGraph 5) (delVertex (completeGraph 6) i) := by
      refine embed (fun x : Fin 5 => x) (fun _ _ h => h) ?_
      intro a b
      simp [completeGraph, delVertex]
      exact (inj i).eq_iff.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | ⟨i,p⟩)
      · exact p.1 (.trans (k 0) (.delVertex (G := completeGraph 6) (⟨0, by decide⟩)))
      · exact p.1 (k i)
    · intro v
      exact .inr ⟨(⟨0, by change 0 < 5; decide⟩), small _ (by change 4 < 5; decide)⟩
    · intro u v h
      change decide (u ≠ v) = true at h
      have ne : u ≠ v := of_decide_eq_true h
      have other : ∀ a b : Fin 6, ∃ c : Fin 6, a ≠ c ∧ b ≠ c := by decide
      obtain ⟨w,uw,vw⟩ := other u v
      obtain ⟨i,hi⟩ := pre w u uw
      obtain ⟨j,hj⟩ := pre w v vw
      refine .inr ⟨w, five _ rfl i j (fun e => ne (hi.symm.trans ((congrArg _ e).trans hj))) ?_⟩
      dsimp only [delVertex, delEdge]
      exact if_pos (Or.inl ⟨hi,hj⟩)
    · intro u v _
      exact .inr ⟨(⟨0, by change 0 < 5; decide⟩), small _ (by change 4 < 5; decide)⟩
  clear count five small inj pre
  have pair {A B G : FinGraph} (a : ¬ IsPlanar A) (b : ¬ IsPlanar B)
      (f : Fin A.n → Fin G.n) (g : Fin B.n → Fin G.n)
      (hf : Function.Injective f) (hg : Function.Injective g)
      (ef : ∀ i j, A.adj i j = G.adj (f i) (f j))
      (eg : ∀ i j, B.adj i j = G.adj (g i) (g j))
      (dis : ∀ i j, f i ≠ g j) : ¬ IsApex G := by
    rintro (p | ⟨v,p⟩)
    · exact a (planar (embed f hf ef) p)
    by_cases h : ∃ i, f i = v
    · obtain ⟨i,rfl⟩ := h
      exact b (planar (subdel _ g hg (fun j => (dis i j).symm) eg) p)
    · exact a (planar (subdel _ f hf (fun i e => h ⟨i,e⟩) ef) p)
  have sides (G : FinGraph) (x y : Fin G.n) (s : Fin G.n → Bool)
      (xy : x ≠ y) (a : ¬ IsPlanar (inducedSubgraph G (side1MinusX x y s)))
      (b : ¬ IsPlanar (inducedSubgraph G (side2MinusY x y s)))
      (T : FinGraph) (e : T.n = G.n)
      (same : ∀ i j : Fin G.n, (i ≠ x ∧ j ≠ x ∨
          side2MinusY x y s i = true ∧ side2MinusY x y s j = true) →
          G.adj i j = T.adj (Fin.cast e.symm i) (Fin.cast e.symm j)) : ¬ IsApex T := by
    clear planar embed subdel apex size edges six
    let l := (List.finRange G.n).filter (side1MinusX x y s)
    let r := (List.finRange G.n).filter (side2MinusY x y s)
    have hl (i) : side1MinusX x y s (l.get i) = true :=
      (List.mem_filter.mp (l.get_mem i)).2
    have hr (i) : side2MinusY x y s (r.get i) = true :=
      (List.mem_filter.mp (r.get_mem i)).2
    have nx (i) : l.get i ≠ x := by
      have h := hl i
      simp only [side1MinusX, decide_eq_true_eq] at h
      exact fun he => h.elim (fun hy => xy (he.symm.trans hy)) (fun hn => hn.1 he)
    have ci : Function.Injective (Fin.cast e.symm) := by
      intro i j h
      have he := congrArg Fin.val h
      exact Fin.ext he
    refine pair a b (Fin.cast e.symm ∘ l.get) (Fin.cast e.symm ∘ r.get)
      (ci.comp (List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _)))
      (ci.comp (List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _)))
      (fun i j => same _ _ (.inl ⟨nx i, nx j⟩))
      (fun i j => same _ _ (.inr ⟨hr i, hr j⟩)) ?_
    intro i j h
    have he : l.get i = r.get j := ci h
    have h1 := hl i
    have h2 := hr j
    simp only [side1MinusX, side2MinusY, decide_eq_true_eq] at h1 h2
    rw [← he] at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact xy (h2.symm.trans h1)
    · exact h2.1 h1
    · exact h1.1 h2
    · exact Bool.noConfusion (h1.2.symm.trans h2.2)
  refine ⟨fun _ _ => planar, fun _ _ => apex, fun _ _ m => (size m).1,
    fun _ _ => edges, six, ?_, ?_, ?_⟩
  · intro A B a b
    let f : Fin A.n → Fin (A.n+B.n) := fun i => ⟨i.val, by omega⟩
    let g : Fin B.n → Fin (A.n+B.n) := fun i => ⟨A.n+i.val, by omega⟩
    refine pair a b f g ?_ ?_ ?_ ?_ ?_
    · intro i j h
      unfold f at h
      have he := congrArg Fin.val h
      exact Fin.ext he
    · intro i j h
      unfold g at h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    · intro i j
      simp [f, disjointUnion]
    · intro i j
      have ng (k : Fin B.n) : ¬ A.n + k.val < A.n := by omega
      simp [g, disjointUnion, ng]
    · intro i j
      unfold f g
      intro h
      have he := congrArg Fin.val h
      dsimp at he
      omega
  · intro G x y s sep a b
    exact sides G x y s sep.1 a b G rfl (fun _ _ _ => rfl)
  · rintro G x y u s m sep ux uy su edge ⟨a,b⟩
    refine sides G x y s sep.1 a b (delEdge G x u) rfl ?_ (m.2.2.1 x u edge)
    intro i j h
    dsimp only [delEdge, Fin.cast]
    simp only [side2MinusY, decide_eq_true_eq] at h
    split
    · next bad =>
      have nu : ¬ (u = x ∨ u ≠ y ∧ s u = false) :=
        fun z => z.elim ux (fun c => Bool.noConfusion (su.symm.trans c.2))
      exfalso
      change (i = x ∧ j = u) ∨ (i = u ∧ j = x) at bad
      rcases bad with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> rw [hi,hj] at h
      · exact h.elim (fun t => t.1 rfl) (fun t => nu t.2)
      · exact h.elim (fun t => t.2 rfl) (fun t => nu t.1)
    · rfl
