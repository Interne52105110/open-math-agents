import OMAStatements.S_mo_436831
import Mathlib

/-!
(I) A cover can be shrunk to one path per colour (at most min b k paths); each path is strictly
increasing since edges go upward, hence has no repeated vertex and length at most N.
(II) A chain of incidence vertices stays in one row, so the heads of the paths give a set cover;
conversely each chosen row gives the path of all its incidences in increasing column order.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436831.main := by
  refine ⟨?_, ?_⟩
  · intro N k b E h c
    constructor
    · rintro ⟨ps, hlen, hpath, hcov⟩
      choose P hP using hcov
      refine ⟨(Finset.univ.image P).toList, ?_, ?_, ?_⟩
      · rw [Finset.length_toList]
        refine le_min ?_ ?_
        · calc (Finset.univ.image P).card ≤ ps.toFinset.card := Finset.card_le_card (by
                intro p hp
                rw [Finset.mem_image] at hp
                obtain ⟨i, _, rfl⟩ := hp
                exact List.mem_toFinset.mpr (hP i).1)
            _ ≤ ps.length := List.toFinset_card_le ps
            _ ≤ b := hlen
        · calc (Finset.univ.image P).card ≤ (Finset.univ : Finset (Fin k)).card :=
                Finset.card_image_le
            _ = k := by rw [Finset.card_univ, Fintype.card_fin]
      · intro p hp
        rw [Finset.mem_toList, Finset.mem_image] at hp
        obtain ⟨i, _, rfl⟩ := hp
        refine ⟨hpath _ (hP i).1, ?_⟩
        have hlt : (P i).IsChain (· < ·) := (hpath _ (hP i).1).2.imp (fun x y hxy => h x y hxy)
        have hpw : (P i).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hlt
        have hnd : (P i).Nodup := hpw.imp ne_of_lt
        exact hnd.length_le_card.trans_eq (Fintype.card_fin N)
      · intro i
        exact ⟨P i, Finset.mem_toList.mpr (Finset.mem_image_of_mem P (Finset.mem_univ i)), (hP i).2⟩
    · rintro ⟨ps, hlen, hpath, hcov⟩
      exact ⟨ps, le_trans hlen (min_le_left _ _), fun p hp => (hpath p hp).1, hcov⟩
  · intro m n b a _
    have hrow : ∀ (tl : List (OMA.S_mo_436831.Inc a)) (x : OMA.S_mo_436831.Inc a),
        (x :: tl).IsChain (@OMA.S_mo_436831.edge m n a) → ∀ v ∈ x :: tl, x.val.1 = v.val.1 := by
      intro tl
      induction tl with
      | nil =>
        intro x _ v hv
        rw [List.mem_singleton] at hv
        rw [hv]
      | cons y t ih =>
        intro x hx v hv
        rw [List.isChain_cons_cons] at hx
        rcases List.mem_cons.mp hv with hv | hv
        · rw [hv]
        · exact hx.1.1.trans (ih y hx.2 v hv)
    constructor
    · rintro ⟨s, hs, hcov⟩
      let row : Fin m → List (OMA.S_mo_436831.Inc a) := fun i => (List.finRange n).filterMap
        (fun j => if hj : a i j = true then some ⟨(i, j), hj⟩ else none)
      have hmem : ∀ i j (hj : a i j = true), (⟨(i, j), hj⟩ : OMA.S_mo_436831.Inc a) ∈ row i := by
        intro i j hj
        rw [List.mem_filterMap]
        exact ⟨j, List.mem_finRange j, dif_pos hj⟩
      have hchain : ∀ i, (row i).IsChain (@OMA.S_mo_436831.edge m n a) := by
        intro i
        apply List.Pairwise.isChain
        apply List.Pairwise.filterMap _ _ (List.sortedLT_finRange n).pairwise
        intro j j' hjj' u hu u' hu'
        by_cases hj : a i j = true
        · by_cases hj' : a i j' = true
          · rw [dif_pos hj, Option.some.injEq] at hu
            rw [dif_pos hj', Option.some.injEq] at hu'
            subst hu hu'
            exact show _ ∧ _ from ⟨rfl, hjj'⟩
          · rw [dif_neg hj'] at hu'
            exact absurd hu' (Option.some_ne_none u').symm
        · rw [dif_neg hj] at hu
          exact absurd hu (Option.some_ne_none u).symm
      refine ⟨(s.toList.map row).filter (fun p => decide (p ≠ [])), ?_, ?_, ?_⟩
      · calc _ ≤ (s.toList.map row).length := List.length_filter_le _ _
          _ = s.card := by rw [List.length_map, Finset.length_toList]
          _ ≤ b := hs
      · intro p hp
        rw [List.mem_filter, List.mem_map] at hp
        obtain ⟨⟨i, _, rfl⟩, hne⟩ := hp
        exact ⟨of_decide_eq_true hne, hchain i⟩
      · intro j
        obtain ⟨i, hi, hij⟩ := hcov j
        refine ⟨row i, ?_, ⟨(i, j), hij⟩, hmem i j hij, rfl⟩
        rw [List.mem_filter, List.mem_map]
        exact ⟨⟨i, Finset.mem_toList.mpr hi, rfl⟩, decide_eq_true (List.ne_nil_of_mem (hmem i j hij))⟩
    · rintro ⟨ps, hlen, hpath, hcov⟩
      refine ⟨(ps.filterMap (fun p => p.head?.map (fun v => v.val.1))).toFinset, ?_, ?_⟩
      · exact (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans hlen)
      · intro j
        obtain ⟨p, hp, v, hv, hvj⟩ := hcov j
        obtain ⟨hne, hch⟩ := hpath p hp
        cases p with
        | nil => exact absurd rfl hne
        | cons w tl =>
          refine ⟨w.val.1, ?_, ?_⟩
          · rw [List.mem_toFinset, List.mem_filterMap]
            exact ⟨w :: tl, hp, rfl⟩
          · rw [hrow tl w hch v hv, ← hvj]
            exact v.property
