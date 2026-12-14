import OMAStatements.S_mo_300964
import Mathlib

/-!
Take a finite subcover on each compact piece and pull covers back
along continuous maps. For each basic open set take a maximal antichain
of conditions witnessing containment, then collect their indices.
-/

open OMA.S_mo_300964 Set TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_300964.main := by
  classical
  refine ⟨?_, ?_, fun _ _ _ S => HereditarilyLindelofSpace.isLindelof S, ?_⟩
  · intro Y _ S
    have sigma : OMA.S_mo_300964.IsSigmaCompact S → IsMenger S := by
      rintro ⟨K, hk, rfl⟩ U hu
      have sub (n : ℕ) : ∃ F : Finset (Set Y), (F : Set (Set Y)) ⊆ U n ∧
          K n ⊆ ⋃ V ∈ F, V := by
        obtain ⟨s, hs, hf, hc⟩ := (hk n).elim_finite_subcover_image (c := id)
          (hu n).1 ((subset_iUnion K n).trans (hu n).2)
        exact ⟨hf.toFinset, by simpa only [Set.Finite.coe_toFinset] using hs, by simpa only [Set.Finite.mem_toFinset, id_eq] using hc⟩
      choose F hF hc using sub
      exact ⟨F, hF, iUnion_mono hc⟩
    refine ⟨fun h => sigma ⟨fun _ => S, fun _ => h, (iUnion_const (ι := ℕ) S).symm⟩, sigma, ?_, ?_⟩
    · intro hr U hu
      obtain ⟨V, hv, hc⟩ := hr U hu
      exact ⟨fun n => {V n}, by simpa using hv, by simpa using hc⟩
    · intro hm
      apply isLindelof_of_countable_subcover
      intro ι U ho hu
      obtain ⟨F, hf, hc⟩ := hm (fun _ => range U) (fun _ => ⟨by
        rintro _ ⟨i, rfl⟩
        exact ho i, by simpa using hu⟩)
      have liftU (n : ℕ) (v : ↥(F n)) : ∃ i, U i = v.val := hf n v.property
      choose j hj using liftU
      refine ⟨⋃ n, range (j n), countable_iUnion fun _ => countable_range _, ?_⟩
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hc hx)
      obtain ⟨v, hv, h⟩ := mem_iUnion₂.mp hn
      exact mem_iUnion₂.mpr ⟨j n ⟨v, hv⟩, mem_iUnion.mpr ⟨n, mem_range_self _⟩,
        by rw [hj]; exact h⟩
  · intro X Y _ _ f S hf
    let W (U : ℕ → Set (Set Y)) (n : ℕ) := (fun V => f ⁻¹' V) '' U n
    have pull (U : ℕ → Set (Set Y)) (hu : ∀ n, (∀ V ∈ U n, IsOpen V) ∧
        f '' S ⊆ ⋃ V ∈ U n, V) (n : ℕ) :
        (∀ V ∈ W U n, IsOpen V) ∧ S ⊆ ⋃ V ∈ W U n, V := by
      constructor
      · rintro _ ⟨V, hv, rfl⟩
        exact ((hu n).1 V hv).preimage hf
      · intro x hx
        obtain ⟨V, hv, hm⟩ := mem_iUnion₂.mp ((hu n).2 (mem_image_of_mem f hx))
        exact mem_iUnion₂.mpr ⟨_, ⟨V, hv, rfl⟩, hm⟩
    refine ⟨?_, ?_, ?_, fun h => h.image hf⟩
    · rintro ⟨K, hk, rfl⟩
      exact ⟨fun n => f '' K n, fun n => (hk n).image hf, image_iUnion⟩
    · intro hr U hu
      obtain ⟨V, hv, hc⟩ := hr _ (pull U hu)
      have liftV (n : ℕ) : ∃ B ∈ U n, f ⁻¹' B = V n := hv n
      choose B hb he using liftV
      refine ⟨B, hb, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hc hx)
      rw [← he] at hn
      exact mem_iUnion.mpr ⟨n, hn⟩
    · intro hm U hu
      obtain ⟨F, hf', hc⟩ := hm _ (pull U hu)
      have liftF (n : ℕ) (v : ↥(F n)) : ∃ B ∈ U n, f ⁻¹' B = v.val := hf' n v.property
      choose B hb he using liftF
      refine ⟨fun n => Finset.univ.image (B n), ?_, ?_⟩
      · intro n V hv
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
        exact hb n v
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hc hx)
        obtain ⟨v, hv, h⟩ := mem_iUnion₂.mp hn
        refine mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨B n ⟨v, hv⟩,
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩⟩
        exact show x ∈ f ⁻¹' B n ⟨v, hv⟩ by rw [he]; exact h
  · intro T _ Y _ _ S ι V cond ccc ho hd
    have thin (B : Set Y) : ∃ J : Set ι, J.Countable ∧ ∀ p : T,
        (∃ i, p ≤ cond i ∧ B ⊆ V i) → ∃ r, r ≤ p ∧ ∃ j ∈ J, r ≤ cond j ∧ B ⊆ V j := by
      let D := {p : T | ∃ i, p ≤ cond i ∧ B ⊆ V i}
      let C := {A : Set T | A ⊆ D ∧ IsForcingAntichain A}
      have chain (c : Set (Set T)) (hc : c ⊆ C) (ht : IsChain (· ⊆ ·) c) :
          ∃ u ∈ C, ∀ s ∈ c, s ⊆ u := by
        refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩,
          fun _ hs => subset_sUnion_of_mem hs⟩
        rintro p ⟨a, ha, hp⟩ q ⟨b, hb, hq⟩
        rcases ht.total ha hb with h | h
        · exact (hc hb).2 p (h hp) q hq
        · exact (hc ha).2 p hp q (h hq)
      obtain ⟨A, hA⟩ := zorn_subset C chain
      have ca : Countable A := (ccc A hA.prop.2).to_subtype
      have pick (a : A) : ∃ i, a.val ≤ cond i ∧ B ⊆ V i := hA.prop.1 a.property
      choose j hj using pick
      refine ⟨range j, countable_range _, fun p hp => ?_⟩
      have compat : ∃ a ∈ A, ∃ r, r ≤ p ∧ r ≤ a := by
        by_contra hn
        have hnew : insert p A ∈ C := by
          refine ⟨insert_subset hp hA.prop.1, ?_⟩
          rintro a (rfl | ha) b (rfl | hb) hab ⟨r, hr, hs⟩
          · exact hab rfl
          · exact hn ⟨b, hb, r, hr, hs⟩
          · exact hn ⟨a, ha, r, hs, hr⟩
          · exact hA.prop.2 a ha b hb hab ⟨r, hr, hs⟩
        have hmem : p ∈ A := hA.2 hnew (subset_insert _ _) (mem_insert _ _)
        exact hn ⟨p, hmem, p, le_rfl, le_rfl⟩
      obtain ⟨a, ha, r, hr, hs⟩ := compat
      exact ⟨r, hr, j ⟨a, ha⟩, mem_range_self _, hs.trans (hj ⟨a, ha⟩).1, (hj ⟨a, ha⟩).2⟩
    choose J hJ h using thin
    refine ⟨⋃ B ∈ countableBasis Y, J B,
      (countable_countableBasis Y).biUnion (fun B _ => hJ B), ?_⟩
    intro y hy q
    obtain ⟨p, hp, i, hi, hiy⟩ := hd y hy q
    obtain ⟨B, hb, hyb, hbi⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hiy (ho i)
    obtain ⟨r, hr, j, hj, hjr, hbj⟩ := h B p ⟨i, hi, hbi⟩
    exact ⟨r, hr.trans hp, j, mem_iUnion₂.mpr ⟨B, hb, hj⟩, hjr, hbj hyb⟩
