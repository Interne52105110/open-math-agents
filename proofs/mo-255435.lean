import OMAStatements.S_mo_255435
import Mathlib

/-!
At each height enumerate its predecessors. For a coordinate x, descend to
the first predecessor at least x and record the maximum index on this walk.
The resulting functions have finite sublevel sets and agree modulo finite
changes on overlaps. Take all finite rational modifications at each level.
-/

open Cardinal Ordinal Set OMA.S_mo_255435 in
theorem OMA.solution : type_of% @OMA.S_mo_255435.main := by
  classical
  let A := Iio (ω₁ : Ordinal.{0})
  have ct (a : A) : (Iio a).Countable := by
    have h : (Iio a.val).Countable := by
      rw [← le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, lift_le_aleph0, ← lt_aleph_one_iff]
      exact lt_omega_iff_card_lt.mp a.property
    exact MapsTo.countable_of_injOn (f := fun x : A => x.val)
      (fun _ hx => hx) Subtype.val_injective.injOn h
  choose e he using fun a : A => countable_iff_exists_injOn.mp (ct a)
  have pick (a x : A) : ∃ y : A, x < a →
      x ≤ y ∧ y < a ∧ ∀ z, x ≤ z → z < a → e a y ≤ e a z := by
    by_cases h : x < a
    · have hp : ∃ n, ∃ y, x ≤ y ∧ y < a ∧ e a y = n := ⟨_, x, le_rfl, h, rfl⟩
      obtain ⟨y, hy, ya, eq⟩ := Nat.find_spec hp
      exact ⟨y, fun _ => ⟨hy, ya, fun z hz za => eq.le.trans
        (Nat.find_min' hp ⟨z, hz, za, rfl⟩)⟩⟩
    exact ⟨a, fun hx => (h hx).elim⟩
  choose p hp using pick
  have wf : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
  let step := fun (a : A) (recF : ∀ b : A, b < a → A → ℕ) (x : A) =>
    if h : x < a then max (e a (p a x)) (recF (p a x) (hp a x h).2.1 x) else 0
  let f : A → A → ℕ := wf.fix step
  have eqf (a x : A) (h : x < a) :
      f a x = max (e a (p a x)) (f (p a x) x) := by
    conv => lhs; unfold f; rw [WellFounded.fix_eq]
    exact dif_pos h
  have small (a : A) (n : ℕ) : {y | y < a ∧ e a y ≤ n}.Finite := by
    apply Set.Finite.of_finite_image (f := e a) _ ((he a).mono (fun _ h => h.1))
    exact (finite_Iic n).subset (image_subset_iff.mpr fun _ h => h.2)
  have good (a : A) :
      (∀ n, {x | x < a ∧ f a x ≤ n}.Finite) ∧
      ∀ b, b < a → {x | x < b ∧ f a x ≠ f b x}.Finite := by
    induction a using wf.induction with
    | h a ih =>
      constructor
      · intro n
        apply ((small a n).biUnion (t := fun y => insert y {x | x < y ∧ f y x ≤ n})
          (fun y hy => ((ih y hy.1).1 n).insert y)).subset
        rintro x ⟨hx, h⟩
        rw [eqf a x hx, max_le_iff] at h
        obtain ⟨xy, ya, _⟩ := hp a x hx
        refine mem_iUnion₂.mpr ⟨p a x, ⟨ya, h.1⟩, ?_⟩
        exact xy.eq_or_lt.imp_right fun hxy => ⟨hxy, h.2⟩
      intro b hb
      let bad := fun y => {x | x < y ∧ x < b ∧ f y x ≠ f b x}
      have hb' (y : A) (hy : y < a) : (bad y).Finite := by
        rcases lt_trichotomy y b with l | rfl | l
        · exact ((ih b hb).2 y l).subset fun _ h => ⟨h.1, Ne.symm h.2.2⟩
        · simp [bad]
        exact ((ih y hy).2 b l).subset fun _ h => h.2
      apply ((small a (e a b)).biUnion
        (t := fun y => insert y ({x | x < y ∧ f y x ≤ e a b} ∪ bad y))
        (fun y hy => (((ih y hy.1).1 _).union (hb' y hy.1)).insert y)).subset
      rintro x ⟨hx, hn⟩
      have xa := hx.trans hb
      obtain ⟨xy, ya, hmin⟩ := hp a x xa
      have le := hmin b hx.le hb
      refine mem_iUnion₂.mpr ⟨p a x, ⟨ya, le⟩, ?_⟩
      rcases xy.eq_or_lt with h | h
      · exact Or.inl h
      right
      by_cases hl : f (p a x) x ≤ e a b
      · exact Or.inl ⟨h, hl⟩
      rw [eqf a x xa, max_eq_right (le.trans (le_of_not_ge hl))] at hn
      exact Or.inr ⟨h, hx, hn⟩
  let err := fun t : Node => {x | x < t.height ∧ t.val x ≠ (f t.height x : ℚ)}
  let T := {t : Node | (err t).Finite}
  refine ⟨T, ?_, ?_, ?_⟩
  · intro s t ht h
    change (err t).Finite at ht
    have hc : {x | x < s.height ∧ f t.height x ≠ f s.height x}.Finite := by
      rcases h.1.eq_or_lt with heq | hl
      · simp [heq]
      exact (good _).2 _ hl
    apply (ht.union hc).subset
    rintro x ⟨hx, hn⟩
    by_cases heq : f t.height x = f s.height x
    · rw [h.2 x hx, ← heq] at hn
      exact Or.inl ⟨hx.trans_le h.1, hn⟩
    exact Or.inr ⟨hx, heq⟩
  · intro a
    constructor
    · let t : Node := ⟨a, fun x => if x < a then (f a x : ℚ) else 0,
        fun x hx => if_neg (not_lt.mpr hx)⟩
      refine ⟨t, ?_, rfl⟩
      apply finite_empty.subset
      rintro x ⟨hx, hn⟩
      exact (hn (if_pos hx)).elim
    let code := fun t : Node => (fun x => (x, t.val x)) '' err t
    apply MapsTo.countable_of_injOn (f := code) _ _
      (countable_ofPred_finite_subset ((ct a).prod (countable_univ : (univ : Set ℚ).Countable)))
    · rintro t ⟨ht, ha⟩
      refine ⟨Set.Finite.image _ (show (err t).Finite from ht), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨ha ▸ (show x < t.height from hx.1), mem_univ _⟩
    · have recover (t u : Node) (h : code t = code u) (x : A) (hx : x ∈ err t) :
          t.val x = u.val x := by
        have hm : (x, t.val x) ∈ code u := h ▸ mem_image_of_mem _ hx
        obtain ⟨y, _, heq⟩ := hm
        obtain ⟨rfl, heq'⟩ := Prod.mk.inj heq
        exact heq'.symm
      rintro ⟨b,v,hv⟩ ⟨_, hb⟩ ⟨c,w,hw⟩ ⟨_, hc⟩ heq
      change b = a at hb
      change c = a at hc
      subst b c
      suffices v = w by subst w; rfl
      funext x
      by_cases hx : x < a
      · by_cases h : v x = (f a x : ℚ)
        · by_cases k : w x = (f a x : ℚ)
          · exact h.trans k.symm
          exact (recover _ _ heq.symm x ⟨hx, k⟩).symm
        exact recover _ _ heq x ⟨hx, h⟩
      exact (hv x (le_of_not_gt hx)).trans (hw x (le_of_not_gt hx)).symm
  · rintro ⟨b, hb, chain⟩
    let nextA : A → A := fun x => ⟨Order.succ x.val, (isSuccLimit_omega 1).succ_lt x.property⟩
    have ltN (x : A) : x < nextA x := Order.lt_succ x.val
    let g := fun x => (b (nextA x)).val x
    have agree (a x : A) (hx : x < a) : g x = (b a).val x := by
      have h : nextA x ≤ a := Order.succ_le_of_lt (show x.val < a.val from hx)
      exact (chain _ _ h).2 x (by rw [(hb _).2]; exact ltN x)
    have fin (q : ℚ) : {x | g x = q}.Finite := by
      by_contra hi
      let d := Set.Infinite.natEmbedding _ hi
      let u := fun n => nextA (d n).val
      let a : A := ⟨⨆ n, (u n).val, Ordinal.iSup_lt_omega_one (fun n => (u n).property)⟩
      obtain ⟨m, hm⟩ := exists_nat_gt q
      have ht : (err (b a)).Finite := (hb a).1
      have hf := ht.union ((good (b a).height).1 m)
      have hr : (range (fun n => (d n).val)).Finite := by
        apply hf.subset
        rintro _ ⟨n, rfl⟩
        have hx : (d n).val < a := (ltN _).trans_le (show u n ≤ a from
          Ordinal.le_iSup (fun i => (u i).val) n)
        have hy : (d n).val < (b a).height := by rw [(hb _).2]; exact hx
        by_cases h : (b a).val (d n).val = (f (b a).height (d n).val : ℚ)
        · right
          refine ⟨hy, ?_⟩
          have eq : g (d n).val = q := (d n).property
          rw [agree a _ hx, h] at eq
          exact_mod_cast (eq.trans_lt hm).le
        exact Or.inl ⟨hy, h⟩
      exact (infinite_range_of_injective (Subtype.val_injective.comp d.injective)) hr
    have hc : (univ : Set A).Countable := by
      apply (countable_iUnion (fun q => (fin q).countable)).mono
      exact fun x _ => mem_iUnion.mpr ⟨g x, rfl⟩
    have hu : (Iio (ω₁ : Ordinal.{0})).Countable := countable_univ_iff.mp hc
    rw [← le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, lift_le_aleph0, ← lt_aleph_one_iff, card_omega] at hu
    exact lt_irrefl _ hu
