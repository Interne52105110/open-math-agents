import OMAStatements.S_mo_203476
import Mathlib

/-!
Pass to complements of the cover. At most one side can have size above one.
On the large side every nonsingleton subset has a unique neighbor somewhere.
Removing a failing singleton gives peeling. Conversely pad a peeling set with
one isolated vertex on each side.
-/

open OMA.S_mo_203476 in
theorem OMA.solution : type_of% @OMA.S_mo_203476.main := by
  classical
  intro A B _ _ R pa pb k
  let safe {D E : Type} (r : D → E → Prop) (U : Finset D) (V : Finset E) :=
    ∀ X ⊆ U, ∀ Y ⊆ V, ¬ critical r X Y
  have swap {D E : Type} {r : D → E → Prop} {U : Finset D} {V : Finset E}
      (h : safe r U V) : safe (flip r) V U := by
    intro Y hy X hx hc
    exact h X hx Y hy ⟨hc.1.symm, hc.2.2, hc.2.1⟩
  have extractSide {D E : Type} {r : D → E → Prop} {U : Finset D} {V : Finset E}
      (h : safe r U V) (hu : k + 1 ≤ U.card) : ∃ W, peel r W ∧ k ≤ W.card := by
    have big (X : Finset D) (hx : X ⊆ U) (hc : 2 ≤ X.card) : ∃ b, one r X b := by
      by_contra! hn
      apply h X hx ∅ (Finset.empty_subset _)
      refine ⟨Or.inl (Finset.card_pos.mp (by omega)), ?_, ?_⟩
      · intro a _ ha
        rcases ha with ha | ha
        · have := ha.1; omega
        · rw [ha.1, Finset.card_empty] at hc
          omega
      · intro b _ hb
        rcases hb with hb | hb
        · have := hb.1; simp at this
        · exact hn b hb.2
    by_cases hp : peel r U
    · exact ⟨U, hp, by omega⟩
    unfold peel at hp
    push Not at hp
    obtain ⟨Z, hz, hne, hn⟩ := hp
    have hz1 : Z.card = 1 := by
      have := Finset.card_pos.mpr hne
      by_contra hc
      obtain ⟨b, hb⟩ := big Z hz (by omega)
      exact hn b hb
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hz1
    have hzu := hz (Finset.mem_singleton_self z)
    refine ⟨U.erase z, ?_, by rw [Finset.card_erase_of_mem hzu]; omega⟩
    intro X hx hne'
    obtain ⟨b, a, ha, hr, huniq⟩ := big (insert z X)
      (Finset.insert_subset hzu (hx.trans (Finset.erase_subset _ _))) (by
        rw [Finset.card_insert_of_notMem (fun hz' => Finset.notMem_erase z U (hx hz'))]
        have := Finset.card_pos.mpr hne'
        omega)
    refine ⟨b, a, ?_, hr, fun t ht => huniq t (Finset.mem_insert_of_mem ht)⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact False.elim (hn b ⟨_, Finset.mem_singleton_self _, hr,
        fun t ht _ => Finset.mem_singleton.mp ht⟩)
    · exact ha
  have buildSide {D E : Type} {r : D → E → Prop} (p : padded r) (q : padded (flip r))
      (W : Finset D) (hw : peel r W) (hk : k ≤ W.card) :
      ∃ U V, safe r U V ∧ k + 2 ≤ U.card + V.card := by
    obtain ⟨z, z', hzz, hz, _⟩ := p
    obtain ⟨b, b', hbb, _, hb'⟩ := q
    have avoid (a : D) (ha : ∀ t, ¬ r a t) : a ∉ W := by
      intro h
      obtain ⟨t, x, hx, hr, _⟩ := hw {a} (Finset.singleton_subset_iff.mpr h)
        (Finset.singleton_nonempty _)
      rw [Finset.mem_singleton.mp hx] at hr
      exact ha t hr
    refine ⟨insert z W, {b}, ?_, by
      rw [Finset.card_insert_of_notMem (avoid z hz), Finset.card_singleton]; omega⟩
    intro X hx Y hy hc
    have ye : Y = ∅ := by
      by_contra he
      obtain ⟨y, hyy⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have eq : Y = {b} := Finset.Subset.antisymm hy
        (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hy hyy) ▸ hyy))
      exact hc.2.2 b' (fun h => hbb (Finset.mem_singleton.mp (hy h)).symm)
        (Or.inl ⟨by rw [eq, Finset.card_singleton], fun a _ => hb' a⟩)
    subst Y
    have xn := hc.1.resolve_right (by simp)
    by_cases he : (X.erase z).Nonempty
    · have sub : X.erase z ⊆ W := by
        intro a ha
        exact (Finset.mem_insert.mp (hx (Finset.mem_erase.mp ha).2)).resolve_left
          (Finset.mem_erase.mp ha).1
      obtain ⟨t, a, ha, hr, hu⟩ := hw _ sub he
      exact hc.2.2 t (by simp) (Or.inr ⟨rfl, a, (Finset.mem_erase.mp ha).2, hr,
        fun x hxx hxr => hu x (Finset.mem_erase.mpr
          ⟨fun e => hz t (e ▸ hxr), hxx⟩) hxr⟩)
    · have eq : X = {z} := by
        have sub : ∀ x ∈ X, x = z := fun x h => by
          by_contra hne
          exact he ⟨x, Finset.mem_erase.mpr ⟨hne, h⟩⟩
        obtain ⟨x, hh⟩ := xn
        exact Finset.Subset.antisymm (fun y h => Finset.mem_singleton.mpr (sub y h))
          (Finset.singleton_subset_iff.mpr (sub x hh ▸ hh))
      subst X
      exact hc.2.1 z' (by simp [Ne.symm hzz]) (Or.inl ⟨by simp, by simp⟩)
  constructor
  · rintro ⟨S, T, h, hsize⟩
    have hs : safe R Sᶜ Tᶜ := by
      intro X hx Y hy hc
      rcases h X Y hc with ⟨a, ha, ha'⟩ | ⟨b, hb, hb'⟩
      · exact Finset.mem_compl.mp (hx ha) ha'
      · exact Finset.mem_compl.mp (hy hb) hb'
    have size : k + 2 ≤ (Sᶜ).card + (Tᶜ).card := by
      rw [Finset.card_compl, Finset.card_compl]
      omega
    by_cases hu : k + 1 ≤ (Sᶜ).card
    · exact Or.inl (extractSide hs hu)
    by_cases hv : k + 1 ≤ (Tᶜ).card
    · exact Or.inr (extractSide (swap hs) hv)
    exfalso
    apply hs _ (Finset.Subset.refl _) _ (Finset.Subset.refl _)
    refine ⟨Or.inl (Finset.card_pos.mp (by omega)), ?_, ?_⟩
    · intro a _ ha
      rcases ha with ha | ha
      · have := ha.1; omega
      · rw [ha.1, Finset.card_empty] at size
        omega
    · intro b _ hb
      rcases hb with hb | hb
      · have := hb.1; omega
      · rw [hb.1, Finset.card_empty] at size
        omega
  · intro h
    obtain ⟨U, V, hs, size⟩ : ∃ U V, safe R U V ∧ k + 2 ≤ U.card + V.card := by
      rcases h with ⟨W, hw, hk⟩ | ⟨W, hw, hk⟩
      · exact buildSide pa pb W hw hk
      · obtain ⟨V, U, hs, size⟩ := buildSide pb pa W hw hk
        exact ⟨U, V, swap hs, by omega⟩
    refine ⟨Uᶜ, Vᶜ, ?_, ?_⟩
    · intro X Y hc
      by_contra! hn
      exact hs X (fun a ha => by simpa using hn.1 a ha)
        Y (fun b hb => by simpa using hn.2 b hb) hc
    · rw [Finset.card_compl, Finset.card_compl]
      have := Finset.card_le_univ U
      have := Finset.card_le_univ V
      omega
