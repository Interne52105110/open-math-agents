import OMAStatements.S_mo_294730
import Mathlib

/-!
Transfer product compactness through the coordinate projection onto fixed points.
Finite patterns give integral sign cocycles whose parity evaluations realize
every cylinder. Single-coordinate patterns escape every fixed initial segment.
-/

open OMA.S_mo_294730 in
theorem OMA.solution : type_of% @OMA.S_mo_294730.main := by
  classical
  have disc (X : Type) (a : AbGroup X) : ∃ t : TopAbGroup X,
      t.grp = a ∧ t.top = discreteTop X := by
    refine ⟨⟨a, discreteTop X, ?_, fun _ _ => trivial⟩, rfl, rfl⟩
    intro U _ p hp
    exact ⟨(· = p.1), (· = p.2), trivial, trivial, rfl, rfl,
      fun q h k => (Prod.ext h k : q = p).symm ▸ hp⟩
  have dh (X : Type) : OMA.S_mo_294730.IsHausdorff (discreteTop X) :=
    fun x y h => ⟨(· = x), (· = y), trivial, trivial, rfl, rfl,
      fun _ e => h (e.1.symm.trans e.2)⟩
  have dl (X : Type) : OMA.S_mo_294730.IsLocallyCompact (discreteTop X) := by
    intro x
    refine ⟨(· = x), (· = x), trivial, rfl, fun _ h => h, ?_⟩
    intro F _ h
    obtain ⟨U, hu, hx⟩ := h x rfl
    exact ⟨[U], by simpa using hu, fun y e => ⟨U, by simp, e.symm ▸ hx⟩⟩
  refine ⟨?_, ?_⟩
  · intro G H a b f _
    obtain ⟨s, hs, es⟩ := disc G a
    obtain ⟨t, ht, et⟩ := disc H b
    refine ⟨s, t, hs, ht, ?_⟩
    rw [es, et]
    exact ⟨dh G, dl G, dh H, dl H, fun _ _ => trivial,
      fun x => ⟨(· = f x), trivial, rfl, fun _ h => h⟩⟩
  have compact (D X : Type) [Finite D] (t : TopSpace X) (p : (ℕ → D) → X)
      (sur : Function.Surjective p)
      (hp : ∀ U, t.IsOpen U → ∀ x, U (p x) →
        ∃ n : ℕ, ∀ y, (∀ k, k < n → y k = x k) → U (p y)) :
      OMA.S_mo_294730.IsCompact t (fun _ => True) := by
    let _ : TopologicalSpace D := ⊥
    let _ : DiscreteTopology D := ⟨rfl⟩
    intro F ho hc
    let V : {U // F U} → Set (ℕ → D) := fun u => {x | u.val (p x)}
    have hop : ∀ u, IsOpen (V u) := by
      intro u
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨n, hn⟩ := hp _ (ho _ u.property) x hx
      refine ⟨⋂ k : Fin n, {y : ℕ → D | y k = x k}, ?_, ?_, ?_⟩
      · exact fun y hy => hn y fun k hk => Set.mem_iInter.mp hy ⟨k,hk⟩
      · exact isOpen_iInter_of_finite fun k =>
          (isOpen_discrete ({x k} : Set D)).preimage (show _root_.Continuous (fun y : ℕ → D => y k.val) from continuous_apply _)
      · exact Set.mem_iInter.mpr fun _ => rfl
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hop (by
      intro x _
      obtain ⟨U, h, h'⟩ := hc (p x) trivial
      exact Set.mem_iUnion.mpr ⟨⟨U,h⟩, h'⟩)
    refine ⟨s.toList.map Subtype.val, ?_, ?_⟩
    · intro U h
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
      exact u.property
    · intro x _
      obtain ⟨y, rfl⟩ := sur x
      obtain ⟨u, hu, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
      exact ⟨u.val, List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩, hy⟩
  have loc (X : Type) (t : TopSpace X)
      (h : OMA.S_mo_294730.IsCompact t (fun _ => True)) :
      OMA.S_mo_294730.IsLocallyCompact t :=
    fun _ => ⟨_, _, t.isOpen_univ, trivial, fun _ _ => trivial, h⟩
  have haus (D : Type) (t : TopSpace (ℕ → D))
      (op : ∀ k d, t.IsOpen (fun x => x k = d)) : OMA.S_mo_294730.IsHausdorff t := by
    intro x y h
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact ⟨_, _, op k (x k), op k (y k), rfl, rfl, fun _ e => hk (e.1.symm.trans e.2)⟩
  have bh := haus (Fin 4) topB fun k _ _ h =>
    ⟨k+1, fun _ e => (e k (by omega)).trans h⟩
  have bc := compact (Fin 4) SheafB topB id Function.surjective_id (fun _ h => h)
  have cc := compact Bool ProfiniteG topCantor id Function.surjective_id (fun _ h => h)
  let z (n : ℕ) (x : ProfiniteG) : Z1ContA := {
    fn := fun g => ⟨fun k => if k < n ∧ x k = true then (if g k then 1 else 0) else 0,
      n, fun _ hk => if_neg fun h => (Nat.not_lt.mpr hk) h.1⟩
    cocycle := by
      intro g h
      apply Subtype.ext
      funext k
      dsimp only [addG, addA, actA]
      have aux (a b : Bool) :
          (if k < n ∧ x k = true then (if xor a b then (1 : ℤ) else 0) else 0) =
          (if k < n ∧ x k = true then (if a then 1 else 0) else 0) +
          (if a then -(if k < n ∧ x k = true then (if b then 1 else 0) else 0)
           else (if k < n ∧ x k = true then (if b then 1 else 0) else 0)) := by
        by_cases e : k < n ∧ x k = true <;> simp only [e, ↓reduceIte] <;>
          cases a <;> cases b <;> rfl
      exact aux (g k) (h k)
    locally_const := by
      refine ⟨n, ?_⟩
      intro g h e
      apply Subtype.ext
      funext k
      by_cases hk : k < n
      · simp [hk, e k hk]
      · simp [hk] }
  have ev (n : ℕ) (x : ProfiniteG) (k : ℕ) :
      evalH1B (phiToH1B (z n x)) k = if k < n then x k else false := by
    change decide ((intMod4 (((z n x).fn (basisG k)).val k)).val % 2 = 1) = _
    dsimp only [z, basisG]
    by_cases h : k < n
    · rcases Bool.eq_false_or_eq_true (x k) with e | e <;> simp [h, e, intMod4]
    · simp [h, intMod4]
  let seq := fun n => z (n+1) (basisG n)
  have nz (n : ℕ) : evalH1B (phiToH1B (seq n)) n ≠ false := by
    unfold seq
    rw [ev]
    simp [basisG]
  have ez : phiToH1B (z 0 zeroG) = zeroH1B := by
    apply congrArg (Quot.mk CohomEqB)
    suffices ∀ a b : Z1ContB, a.fn = b.fn → a = b by
      apply this
      funext g k
      change intMod4 (((z 0 zeroG).fn g).val k) = zeroZ4
      simp [z, intMod4, zeroZ4]
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ h
    cases (show a = b from h)
    rfl
  have lim : ∀ V, quotTopH1B.IsOpen V → V zeroH1B →
      ∃ N, ∀ n, N ≤ n → V (phiToH1B (seq n)) := by
    intro V h hv
    obtain ⟨N, hn⟩ := h zeroZ1B hv
    refine ⟨N, fun n en => ?_⟩
    unfold phiToH1B
    apply hn
    intro g k hk
    change intMod4 (((seq n).fn g).val k) = zeroZ4
    simp [seq, z, basisG, show k ≠ n by omega, intMod4, zeroZ4]
  have ec : OMA.S_mo_294730.Continuous quotTopH1B topCantor evalH1B := by
    intro U hu c hc
    obtain ⟨n, hn⟩ := hu (evalH1B (Quot.mk CohomEqB c)) hc
    refine ⟨n, fun d hd => hn (evalH1B (Quot.mk CohomEqB d)) ?_⟩
    intro k hk
    exact congrArg (fun a : Fin 4 => decide (a.val % 2 = 1)) (hd (basisG k) k hk)
  refine ⟨⟨?_, ?_, ?_, ⟨seq, ?_, lim⟩, ?_⟩, ?_, cc, loc _ _ cc, ec, ?_, ?_⟩
  · let a : AbGroup SheafA := {
      add := addA
      zero := ⟨fun _ => 0, 0, fun _ _ => rfl⟩
      neg := fun x => ⟨fun k => -x.val k, by
        obtain ⟨m, hm⟩ := x.property
        exact ⟨m, fun k hk => by simp [hm k hk]⟩⟩
      add_assoc := fun _ _ _ => Subtype.ext (funext fun _ => Int.add_assoc _ _ _)
      add_comm := fun _ _ => Subtype.ext (funext fun _ => Int.add_comm _ _)
      zero_add := fun _ => Subtype.ext (funext fun _ => Int.zero_add _)
      add_left_neg := fun _ => Subtype.ext (funext fun _ => neg_add_cancel _) }
    obtain ⟨t, _, e⟩ := disc _ a
    exact ⟨t, e, e.symm ▸ dh _, e.symm ▸ dl _⟩
  · let b : AbGroup SheafB := {
      add := addB
      zero := zeroB
      neg := negB
      add_assoc := fun x y w => funext fun k =>
        (by decide : ∀ a b c, addZ4 (addZ4 a b) c = addZ4 a (addZ4 b c)) (x k) (y k) (w k)
      add_comm := fun x y => funext fun k =>
        (by decide : ∀ a b, addZ4 a b = addZ4 b a) (x k) (y k)
      zero_add := fun x => funext fun k =>
        (by decide : ∀ a, addZ4 zeroZ4 a = a) (x k)
      add_left_neg := fun x => funext fun k =>
        (by decide : ∀ a, addZ4 (negZ4 a) a = zeroZ4) (x k) }
    refine ⟨⟨b, topB, ?_, ?_⟩, rfl, bh, bc, loc _ _ bc⟩
    · intro U hu p hp
      obtain ⟨n, hn⟩ := hu (addB p.1 p.2) hp
      have op (x : SheafB) : topB.IsOpen (fun y => ∀ k, k < n → y k = x k) :=
        fun _ h => ⟨n, fun _ e k hk => (e k hk).trans (h k hk)⟩
      refine ⟨_, _, op p.1, op p.2, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      exact fun q h e => hn (addB q.1 q.2) fun k hk => congrArg₂ addZ4 (h k hk) (e k hk)
    · intro U hu x hx
      obtain ⟨n, hn⟩ := hu (negB x) hx
      exact ⟨n, fun y e => hn (negB y) fun k hk => congrArg negZ4 (e k hk)⟩
  · intro H
    let P := fun b : SheafB => ∀ g, H.mem g → actB g b = b
    let t := subtypeTop topB P
    have vanish (x : InvA H) (g : ProfiniteG) (hg : H.mem g) (k : ℕ) (hk : g k = true) :
        x.val.val k = 0 := by
      have e := congrArg (fun a : SheafA => a.val k) (x.property g hg)
      simp only [actA, hk, if_true] at e
      omega
    let f : InvA H → InvB H := fun x => ⟨phi x.val, by
      intro g hg
      funext k
      cases h : g k
      · simp [actB, h]
      · simp [actB, h, phi, vanish x g hg k h, negZ4, intMod4]⟩
    refine ⟨f, fun _ => rfl, ?_, ?_, fun _ _ => trivial, ?_⟩
    · intro x y h
      obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := bh x.val y.val (fun e => h (Subtype.ext e))
      exact ⟨fun z => U z.val, fun z => V z.val, ⟨U,hu,fun _ => Iff.rfl⟩,
        ⟨V,hv,fun _ => Iff.rfl⟩, hx, hy, fun z => hd z.val⟩
    · let Q := fun k (a : Fin 4) => ∀ g, H.mem g → g k = true → negZ4 a = a
      let p : SheafB → InvB H := fun x => ⟨fun k => if Q k (x k) then x k else zeroZ4, by
        intro g hg
        funext k
        dsimp only [actB]
        split
        next hk =>
          by_cases h : Q k (x k)
          · rw [if_pos h]
            exact h g hg hk
          · rw [if_neg h]
            rfl
        next => rfl⟩
      apply loc _ t
      refine compact (Fin 4) (InvB H) t p ?_ ?_
      · intro x
        refine ⟨x.val, Subtype.ext ?_⟩
        funext k
        change (if Q k (x.val k) then x.val k else zeroZ4) = x.val k
        apply if_pos
        intro g hg hk
        have e := congrFun (x.property g hg) k
        change (if g k then negZ4 (x.val k) else x.val k) = x.val k at e
        rw [if_pos hk] at e
        exact e
      · rintro U ⟨V,hv,e⟩ x hx
        obtain ⟨n, hn⟩ := hv (p x).val ((e (p x)).mp hx)
        refine ⟨n, fun y hy => (e (p y)).mpr (hn (p y).val ?_)⟩
        intro k hk
        exact congrArg (fun a => if Q k a then a else zeroZ4) (hy k hk)
    · intro x
      obtain ⟨n, hn⟩ := H.contains_cylinder
      let U := fun b : SheafB => ∀ k, k < n → b k = phi x.val k
      refine ⟨fun b => U b.val, ⟨U, ?_, fun _ => Iff.rfl⟩, fun _ _ => rfl, ?_⟩
      · exact fun _ h => ⟨n, fun _ e k hk => (e k hk).trans (h k hk)⟩
      · intro y hy
        apply Subtype.ext
        funext k
        by_cases hk : k < n
        · exact hy k hk
        · have hm := hn (basisG k) (fun j hj => by simp [basisG, show j ≠ k by omega])
          have he : basisG k k = true := by simp [basisG]
          change intMod4 (y.val.val k) = intMod4 (x.val.val k)
          rw [vanish y _ hm k he, vanish x _ hm k he]
  · exact fun n h => nz n (congrArg (fun q => evalH1B q n) h)
  · intro hd
    obtain ⟨V, ho, hv, he⟩ := hd (z 0 zeroG)
    rw [ez] at hv he
    obtain ⟨n, hn⟩ := lim V ho hv
    exact nz n (congrArg (fun q => evalH1B q n) (he (seq n) (hn n le_rfl)))
  · exact haus Bool topCantor fun k _ _ h =>
      ⟨k+1, fun _ e => (e k (by omega)).trans h⟩
  · rintro U h ⟨x,hx⟩
    obtain ⟨n, hn⟩ := h x hx
    refine ⟨z n x, hn (evalH1B (phiToH1B (z n x))) ?_⟩
    intro k hk
    exact (ev n x k).trans (if_pos hk)
  · intro hd
    obtain ⟨V, ho, hv, he⟩ := hd (z 0 zeroG)
    change V (evalH1B (phiToH1B (z 0 zeroG))) at hv
    change ∀ y, V (evalH1B (phiToH1B y)) → evalH1B (phiToH1B y) = evalH1B (phiToH1B (z 0 zeroG)) at he
    rw [ez] at hv he
    obtain ⟨n, hn⟩ := lim (fun q => V (evalH1B q)) (ec V ho) hv
    exact nz n (congrFun (he (seq n) (hn n le_rfl)) n)
