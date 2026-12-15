import OMAStatements.S_mo_434723
import Mathlib

/-!
Extend consistent sets by Zorn's lemma. The two canonical relations cover
each equivalence class of the universal relation. Duplicate each world so
overlapping edges can be separated while preserving both sets of successors.
-/

set_option maxHeartbeats 1500000 in
open OMA.S_mo_434723 in
theorem OMA.solution : type_of% @OMA.S_mo_434723.main := by
  classical
  have diamonds (M : KripkeModel) (w : M.W) (p : Form) :
      (eval M w (dia p) ↔ ∃ v, M.R w v ∧ eval M v p) ∧
      (eval M w (cdia p) ↔ ∃ v, ¬ M.R w v ∧ eval M v p) := by
    simp [dia, cdia, neg, eval]
  have allE (M : KripkeModel) (w : M.W) (p : Form) :
      eval M w (univ p) ↔ ∀ v, eval M v p := by
    simp only [univ, OMA.S_mo_434723.and, neg, eval]
    constructor
    · intro h v
      by_contra hn
      apply h
      intro f g
      exact hn (if hr : M.R w v then f v hr else g v hr)
    · exact fun h k => k (fun v _ => h v) (fun v _ => h v)
  have sound {p : Form} (h : Provable p) : Valid p := by
    induction h with
    | axDNE => intro M w; simp [neg, eval]
    | axK | axS | axKBox | axKCBox =>
      intro M w
      simp only [eval]
      grind
    | axUnivT =>
      intro M w
      rw [eval, allE]
      exact fun h => h w
    | axUniv4 =>
      intro M w
      simp only [eval, allE]
      exact fun h _ => h
    | axUnivB =>
      intro M w
      simp only [neg, eval, allE]
      exact fun h _ k => k w h
    | mp _ _ h k =>
      intro M w
      have f := h M w
      rw [eval] at f
      exact f (k M w)
    | necBox _ h => intro M w; rw [eval]; exact fun v _ => h M v
    | necCBox _ h => intro M w; rw [eval]; exact fun v _ => h M v
  have mono {A B : Set Form} (h : A ⊆ B) {p} (d : Derives A p) : Derives B p := by
    induction d with
    | hyp x => exact .hyp (h x)
    | thm x => exact .thm x
    | mp _ _ f x => exact .mp f x
  have ded {A : Set Form} {p q} (d : Derives (insert p A : Set Form) q) :
      Derives A (.imp p q) := by
    have weak {r} (h : Derives A r) : Derives A (.imp p r) :=
      .mp (.thm (.axK r p)) h
    induction d with
    | hyp h =>
      rcases h with he | h
      · rw [he]
        exact .mp (.mp (.thm (.axS _ _ _)) (.thm (.axK p (.imp p p)))) (.thm (.axK p p))
      · exact weak (.hyp h)
    | thm h => exact weak (.thm h)
    | mp _ _ h k => exact .mp (.mp (.thm (.axS _ _ _)) h) k
  have empty {p} (d : Derives (∅ : Set Form) p) : Provable p := by
    induction d with
    | hyp h => exact False.elim h
    | thm h => exact h
    | mp _ _ h k => exact .mp h k
  let C := {A : Set Form | ¬ Derives A .bot}
  let World := {A : Set Form // Maximal (· ∈ C) A}
  let H := fun (a : World) => Derives a.val
  have extend (A : Set Form) (p : Form) (hp : ¬ Derives A p) :
      ∃ a : World, A ⊆ a.val ∧ ¬ H a p := by
    have hc : insert (neg p) A ∈ C := fun h =>
      hp (.mp (.thm (.axDNE p)) (ded h))
    have chain : ∀ c ⊆ C, IsChain (· ⊆ ·) c → c.Nonempty →
        ∃ ub ∈ C, ∀ s ∈ c, s ⊆ ub := by
      intro c h hc' ne
      refine ⟨⋃₀ c, ?_, fun _ hs => Set.subset_sUnion_of_mem hs⟩
      have step {r} (d : Derives (⋃₀ c) r) : ∃ s ∈ c, Derives s r := by
        induction d with
        | hyp h =>
          obtain ⟨s, hs, hr⟩ := h
          exact ⟨s, hs, .hyp hr⟩
        | thm h =>
          obtain ⟨s, hs⟩ := ne
          exact ⟨s, hs, .thm h⟩
        | mp _ _ h k =>
          obtain ⟨s, hs, ds⟩ := h
          obtain ⟨t, ht, dt⟩ := k
          rcases hc'.total hs ht with st | ts
          · exact ⟨t, ht, .mp (mono st ds) dt⟩
          · exact ⟨s, hs, .mp ds (mono ts dt)⟩
      intro d
      obtain ⟨s, hs, ds⟩ := step d
      exact h hs ds
    obtain ⟨s, hs, hm⟩ := zorn_subset_nonempty C chain _ hc
    exact ⟨⟨s, hm⟩, (Set.subset_insert ..).trans hs, fun h =>
      hm.1 (Derives.mp (.hyp (hs (Set.mem_insert ..))) h)⟩
  have negative (a : World) (p : Form) : H a (neg p) ↔ ¬ H a p := by
    refine ⟨fun h k => a.property.1 (Derives.mp h k), fun h => ded ?_⟩
    by_contra hn
    have hsub : insert p a.val ⊆ a.val := a.property.2
      (show insert p a.val ∈ C from hn) (Set.subset_insert ..)
    exact h (.hyp (hsub (Set.mem_insert ..)))
  have impH (a : World) (p q : Form) : H a (.imp p q) ↔ (H a p → H a q) := by
    refine ⟨fun h k => .mp h k, fun h => ?_⟩
    by_cases hq : H a q
    · exact .mp (.thm (.axK q p)) hq
    have hn := (negative a p).mpr (mt h hq)
    have hb : Derives (insert p a.val : Set Form) .bot :=
      .mp (mono (Set.subset_insert ..) hn) (.hyp (Set.mem_insert ..))
    exact ded (.mp (.thm (.axDNE q)) (.mp (.thm (.axK .bot (neg q))) hb))
  have allH (a : World) (p : Form) : H a (univ p) ↔ H a (.box p) ∧ H a (.cbox p) := by
    unfold univ OMA.S_mo_434723.and
    rw [negative, impH, negative]
    tauto
  let E := fun (m : Form → Form) (a b : World) => ∀ p, H a (m p) → H b p
  have liftM (m : Form → Form) (hm : m = Form.box ∨ m = Form.cbox)
      (a : World) {p : Form} (h : Derives (fun r => H a (m r)) p) : H a (m p) := by
    induction h with
    | hyp h => exact h
    | thm h =>
      rcases hm with rfl | rfl
      · exact Derives.thm (.necBox h)
      · exact Derives.thm (.necCBox h)
    | mp _ _ h k =>
      rcases hm with rfl | rfl
      · exact Derives.mp (Derives.mp (.thm (.axKBox _ _)) h) k
      · exact Derives.mp (Derives.mp (.thm (.axKCBox _ _)) h) k
  have witness (m : Form → Form) (hm : m = Form.box ∨ m = Form.cbox)
      (a : World) (p : Form) (h : ¬ H a (m p)) : ∃ b, E m a b ∧ ¬ H b p := by
    obtain ⟨b, hb, hn⟩ := extend {r | H a (m r)} p (mt (liftM m hm a) h)
    exact ⟨b, fun _ k => Derives.hyp (hb k), hn⟩
  have cover (a b : World) :
      E univ a b ↔ E Form.box a b ∨ E Form.cbox a b := by
    constructor
    · intro h
      by_contra! hn
      obtain ⟨h1,h2⟩ := hn
      unfold E at h1 h2
      push Not at h1 h2
      obtain ⟨p,hp,np⟩ := h1
      obtain ⟨q,hq,nq⟩ := h2
      have u : H a (univ (.imp (neg p) q)) := by
        apply (allH ..).mpr
        constructor
        · apply liftM Form.box (.inl rfl) a
          apply ded
          have hb : Derives (insert (neg p) {r | H a (.box r)} : Set Form) .bot :=
            .mp (.hyp (Set.mem_insert ..)) (.hyp (Set.mem_insert_of_mem _ hp))
          exact .mp (.thm (.axDNE q)) (.mp (.thm (.axK .bot (neg q))) hb)
        · apply liftM Form.cbox (.inr rfl) a
          exact .mp (.thm (.axK q _)) (.hyp hq)
      exact nq (Derives.mp (h _ u) ((negative b p).mpr np))
    · rintro (h|h) p hp
      · exact h p ((allH ..).mp hp).1
      · exact h p ((allH ..).mp hp).2
  have trans {a b c} (h : E univ a b) (k : E univ b c) : E univ a c :=
    fun p hp => k p (h _ (Derives.mp (.thm (.axUniv4 p)) hp))
  have sym {a b} (h : E univ a b) : E univ b a := by
    intro p hp
    by_contra hn
    have hu := Derives.mp (Derives.thm (.axUnivB (neg p))) ((negative a p).mpr hn)
    apply (negative b _).mp (h _ hu)
    apply (allH ..).mpr
    obtain ⟨hl,hr⟩ := (allH ..).mp hp
    constructor
    · apply liftM Form.box (.inl rfl) b
      exact ded (.mp (.hyp (Set.mem_insert ..)) (.hyp (Set.mem_insert_of_mem _ hl)))
    · apply liftM Form.cbox (.inr rfl) b
      exact ded (.mp (.hyp (Set.mem_insert ..)) (.hyp (Set.mem_insert_of_mem _ hr)))
  have complete (A : Set Form) (p : Form) (h : SemConseq A p) : Derives A p := by
    by_contra hn
    obtain ⟨o, ho, no⟩ := extend A p hn
    let W := {a : World // E univ o a} × Bool
    let v := fun w : W => w.1.val
    let R := fun x y : W => E Form.box (v x) (v y) ∧
      (y.2 = true ∨ ¬ E Form.cbox (v x) (v y))
    let M : KripkeModel := ⟨W, R, fun w i => H (v w) (.var i)⟩
    have truth (q : Form) (x : W) : eval M x q ↔ H (v x) q := by
      induction q generalizing x with
      | var => rw [eval]
      | bot =>
        rw [eval]
        exact iff_of_false id (v x).property.1
      | imp p q ip iq =>
        rw [eval, ip, iq, impH]
      | box q ih =>
        rw [eval]
        constructor
        · intro hx
          by_contra he
          obtain ⟨b, hb, nb⟩ := witness Form.box (.inl rfl) (v x) q he
          let y : W := (⟨b, trans x.1.property ((cover ..).mpr (.inl hb))⟩, true)
          exact nb ((ih y).mp (hx y ⟨hb, .inl rfl⟩))
        · intro hx y hy
          exact (ih y).mpr (hy.1 q hx)
      | cbox q ih =>
        rw [eval]
        constructor
        · intro hx
          by_contra he
          obtain ⟨b, hb, nb⟩ := witness Form.cbox (.inr rfl) (v x) q he
          let y : W := (⟨b, trans x.1.property ((cover ..).mpr (.inr hb))⟩, false)
          have hy : ¬ R x y := fun k => k.2.elim (by decide : false ≠ true) (fun n => n hb)
          exact nb ((ih y).mp (hx y hy))
        · intro hx y hy
          apply (ih y).mpr
          have hc : E Form.cbox (v x) (v y) := by
            by_contra nk
            have he := trans (sym x.1.property) y.1.property
            exact hy ⟨((cover ..).mp he).resolve_right nk, .inr nk⟩
          exact hc q hx
    let x : W := (⟨o, fun r hr => Derives.mp (.thm (.axUnivT r)) hr⟩, true)
    exact no ((truth p x).mp (h M x fun q hq => (truth q x).mpr (Derives.hyp (ho hq))))
  refine ⟨diamonds, ?_, ?_, fun p => ⟨sound, fun h =>
    empty (complete ∅ p (fun M w _ => h M w))⟩⟩
  · intro M w p
    refine ⟨allE M w p, ?_⟩
    simp only [exis, OMA.S_mo_434723.or, neg, eval, (diamonds M w p).1, (diamonds M w p).2]
    constructor
    · intro h
      by_contra hn
      obtain ⟨v, _, hv⟩ := h (fun ⟨v, _, hv⟩ => hn ⟨v, hv⟩)
      exact hn ⟨v, hv⟩
    · rintro ⟨v,hv⟩ h
      by_cases hr : M.R w v
      · exact False.elim (h ⟨v,hr,hv⟩)
      · exact ⟨v,hr,hv⟩
  · intro A p
    refine ⟨?_, complete A p⟩
    intro d M w h
    induction d with
    | hyp k => exact h _ k
    | thm k => exact sound k M w
    | mp _ _ f x =>
      rw [eval] at f
      exact f x
