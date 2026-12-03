import OMAStatements.S_mo_317024
import Mathlib

/-!
A motif of {1, ..., m + 2} either avoids m + 2 (and is a motif of {1, ..., m + 1}) or is
m + 2 added to a motif of {1, ..., m}; adding m + 2 adds (m + 2)(N - (m + 2)) to the energy
and min (m + 2) (N - (m + 2)) to the signature. So the fibers of the energy satisfy the same
two-step recursion as the counts and classes, which gives the first part by induction.
Each energy of a motif of {1, ..., N - 1} is at most N * N * N, so the range used in the
collision counts contains all energies, which gives the third part. The last part is
arithmetic.
-/

open Finset OMA.S_mo_317024 in
theorem OMA.solution : type_of% @OMA.S_mo_317024.main := by
  have memM : ∀ m s, s ∈ motifs m ↔ s ⊆ Icc 1 m ∧ ∀ j ∈ s, j + 1 ∉ s := by
    intro m s
    simp only [motifs, mem_filter, mem_powerset]
  have notin : ∀ m t, t ∈ motifs m → m + 2 ∉ t := by
    intro m t ht h
    have := ((memM m t).mp ht).1 h
    rw [mem_Icc] at this
    omega
  have M0 : motifs 0 = {∅} := by
    ext s
    rw [memM, mem_singleton, Icc_eq_empty (by norm_num), subset_empty]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, by simp⟩
  have M1 : motifs 1 = {∅, {1}} := by
    ext s
    rw [memM, Icc_self, mem_insert, mem_singleton, ← subset_singleton_iff]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun j hj hj1 => ?_⟩
      have h1 := mem_singleton.mp (h hj)
      have h2 := mem_singleton.mp (h hj1)
      omega
  have Eins : ∀ N m (t : Finset ℕ), m + 2 ∉ t →
      energy N (insert (m + 2) t) = (m + 2) * (N - (m + 2)) + energy N t ∧
      signature N (insert (m + 2) t) = min (m + 2) (N - (m + 2)) ::ₘ signature N t := by
    intro N m t ht
    refine ⟨?_, ?_⟩
    · simp only [energy]
      rw [sum_insert ht]
    · simp only [signature]
      rw [insert_val_of_notMem ht, Multiset.map_cons]
  have Fstep : ∀ N m e, (motifs (m + 2)).filter (fun s => energy N s = e) =
      (motifs (m + 1)).filter (fun s => energy N s = e) ∪
      ((motifs m).filter (fun t => (m + 2) * (N - (m + 2)) + energy N t = e)).image
        (insert (m + 2)) := by
    intro N m e
    ext s
    simp only [mem_union, mem_filter, mem_image, memM]
    constructor
    · rintro ⟨⟨hs, hc⟩, he⟩
      by_cases h2 : m + 2 ∈ s
      · right
        have h1 : m + 1 ∉ s := fun h => hc (m + 1) h h2
        refine ⟨s.erase (m + 2), ⟨⟨?_, ?_⟩, ?_⟩, insert_erase h2⟩
        · intro j hj
          rw [mem_erase] at hj
          have := hs hj.2
          have hj1 : j ≠ m + 1 := fun h => h1 (h ▸ hj.2)
          rw [mem_Icc] at this ⊢
          omega
        · intro j hj hj1
          exact hc j (mem_of_mem_erase hj) (mem_of_mem_erase hj1)
        · rw [← (Eins N m _ (notMem_erase _ _)).1, insert_erase h2]
          exact he
      · left
        refine ⟨⟨?_, hc⟩, he⟩
        intro j hj
        have := hs hj
        have hj2 : j ≠ m + 2 := fun h => h2 (h ▸ hj)
        rw [mem_Icc] at this ⊢
        omega
    · rintro (⟨⟨hs, hc⟩, he⟩ | ⟨t, ⟨⟨ht, htc⟩, he⟩, rfl⟩)
      · refine ⟨⟨?_, hc⟩, he⟩
        intro j hj
        have := hs hj
        rw [mem_Icc] at this ⊢
        omega
      · have hn : m + 2 ∉ t := fun h => by
          have := ht h
          rw [mem_Icc] at this
          omega
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro j hj
          rw [mem_insert] at hj
          rw [mem_Icc]
          rcases hj with rfl | hj
          · omega
          · have := ht hj
            rw [mem_Icc] at this
            omega
        · intro j hj hj1
          rw [mem_insert] at hj hj1
          rcases hj with rfl | hj
          · rcases hj1 with h | h
            · omega
            · have := ht h
              rw [mem_Icc] at this
              omega
          · have hj' := ht hj
            rw [mem_Icc] at hj'
            rcases hj1 with h | h
            · omega
            · exact htc j hj h
        · rw [(Eins N m t hn).1]
          exact he
  have E0 : ∀ N, energy N ∅ = 0 := fun N => sum_empty
  have P1 : ∀ N m e, counts N m e = ((motifs m).filter (fun s => energy N s = e)).card ∧
      classes N m e = ((motifs m).filter (fun s => energy N s = e)).image (signature N) := by
    intro N m
    induction m using Nat.twoStepInduction with
    | zero =>
      intro e
      rw [M0, filter_singleton, E0]
      rcases eq_or_ne e 0 with rfl | he
      · simp [counts, classes, signature]
      · simp [counts, classes, he, Ne.symm he]
    | one =>
      intro e
      have E1 : energy N {1} = N - 1 := by
        show ∑ j ∈ {1}, j * (N - j) = N - 1
        rw [sum_singleton, one_mul]
      have hc1 : counts N 1 e = (if e = 0 then 1 else 0) + (if e = N - 1 then 1 else 0) := rfl
      have hcl : classes N 1 e = (if e = 0 then {0} else ∅) ∪
          if e = N - 1 then {({min 1 (N - 1)} : Multiset ℕ)} else ∅ := rfl
      rw [M1, filter_insert, filter_singleton, E0, E1, hc1, hcl]
      by_cases h0 : e = 0 <;> by_cases h1 : e = N - 1
      · rw [if_pos h0.symm, if_pos h1.symm, if_pos h0, if_pos h1, if_pos h0, if_pos h1]
        exact ⟨by rw [card_pair (singleton_ne_empty 1).symm],
          by rw [image_insert, image_singleton, insert_eq]; rfl⟩
      · rw [if_pos h0.symm, if_neg (Ne.symm h1), if_pos h0, if_neg h1, if_pos h0, if_neg h1]
        exact ⟨by rw [insert_empty, card_singleton],
          by rw [insert_empty, image_singleton, union_empty]; rfl⟩
      · rw [if_neg (Ne.symm h0), if_pos h1.symm, if_neg h0, if_pos h1, if_neg h0, if_pos h1]
        exact ⟨rfl, by rw [empty_union, image_singleton]; rfl⟩
      · rw [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg h0, if_neg h1, if_neg h0,
          if_neg h1]
        exact ⟨rfl, by rw [empty_union, image_empty]⟩
    | more m ih0 ih1 =>
      intro e
      rw [Fstep]
      set c := (m + 2) * (N - (m + 2)) with hc
      have hdisj : Disjoint ((motifs (m + 1)).filter (fun s => energy N s = e))
          (((motifs m).filter (fun t => c + energy N t = e)).image (insert (m + 2))) := by
        rw [disjoint_left]
        intro s hs hs'
        rw [mem_filter, memM] at hs
        obtain ⟨t, -, rfl⟩ := mem_image.mp hs'
        have := hs.1.1 (mem_insert_self _ _)
        rw [mem_Icc] at this
        omega
      have hinj : Set.InjOn (insert (m + 2))
          (((motifs m).filter (fun t => c + energy N t = e)) : Set (Finset ℕ)) := by
        intro t ht t' ht' h
        have n1 := notin m t (mem_filter.mp (mem_coe.mp ht)).1
        have n2 := notin m t' (mem_filter.mp (mem_coe.mp ht')).1
        rw [← erase_insert n1, h, erase_insert n2]
      have hfil : (motifs m).filter (fun t => c + energy N t = e) =
          if c ≤ e then (motifs m).filter (fun t => energy N t = e - c) else ∅ := by
        split_ifs with h
        · exact filter_congr (fun t _ => ⟨fun h' => by omega, fun h' => by omega⟩)
        · exact filter_false_of_mem (fun t _ => by omega)
      have hc2 : counts N (m + 2) e =
          counts N (m + 1) e + if c ≤ e then counts N m (e - c) else 0 := rfl
      have hc3 : classes N (m + 2) e = classes N (m + 1) e ∪
          if c ≤ e then (classes N m (e - c)).image
            (fun a => min (m + 2) (N - (m + 2)) ::ₘ a) else ∅ := rfl
      refine ⟨?_, ?_⟩
      · rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, hfil, hc2, (ih1 e).1]
        split_ifs with h
        · rw [(ih0 (e - c)).1]
        · rfl
      · rw [image_union, image_image, hfil, hc3, (ih1 e).2]
        congr 1
        split_ifs with h
        · rw [(ih0 (e - c)).2, image_image]
          apply image_congr
          intro t ht
          rw [Function.comp_apply, Function.comp_apply,
            (Eins N m t (notin m t (mem_filter.mp (mem_coe.mp ht)).1)).2]
        · exact (image_empty _).symm
  have P2 : ∀ N : ℕ, ∀ s ∈ motifs (N - 1), energy N s ≤ N ^ 3 := by
    intro N s hs
    rw [memM] at hs
    have hcard : s.card ≤ N := by
      have := card_le_card hs.1
      rw [Nat.card_Icc] at this
      omega
    have hterm : ∀ j ∈ s, j * (N - j) ≤ N * N := by
      intro j hj
      have := hs.1 hj
      rw [mem_Icc] at this
      exact Nat.mul_le_mul (by omega) (by omega)
    calc energy N s ≤ s.card • (N * N) := sum_le_card_nsmul _ _ _ hterm
      _ = s.card * (N * N) := smul_eq_mul _ _
      _ ≤ N * (N * N) := Nat.mul_le_mul_right _ hcard
      _ = N ^ 3 := by ring
  have P4 : ∀ (N x y : ℕ), x < N → y < N →
      (min x (N - x) = min y (N - y) ↔ x = y ∨ x = N - y) := by
    intro N x y hx hy
    omega
  have P3 : ∀ N : ℕ, collisionCounts N =
      ((((motifs (N - 1)).image (energy N)).filter
        (fun e => 2 ≤ ((motifs (N - 1)).filter (fun s => energy N s = e)).card)).card,
       (((motifs (N - 1)).image (energy N)).filter
        (fun e => 2 ≤ (((motifs (N - 1)).filter
          (fun s => energy N s = e)).image (signature N)).card)).card) := by
    intro N
    have hE : ∀ e, e ∈ (motifs (N - 1)).image (energy N) ↔ e ∈ range (N ^ 3 + 1) ∧
        ((motifs (N - 1)).filter (fun s => energy N s = e)).Nonempty := by
      intro e
      rw [mem_image, mem_range]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨Nat.lt_succ_of_le (P2 N s hs), s, mem_filter.mpr ⟨hs, rfl⟩⟩
      · rintro ⟨-, s, hs⟩
        exact ⟨s, (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩
    simp only [collisionCounts, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · congr 1
      ext e
      rw [mem_filter, mem_filter, hE, (P1 N (N - 1) e).1]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, card_pos.mp (by omega)⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
    · congr 1
      ext e
      rw [mem_filter, mem_filter, hE, (P1 N (N - 1) e).2]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, image_nonempty.mp (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two h2))⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
  exact ⟨P1, P2, P3, P4⟩
