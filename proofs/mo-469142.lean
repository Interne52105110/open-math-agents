import OMAStatements.S_mo_469142
import Mathlib

/-!
Induction on the length n, for all last letters and profiles. For n = 0 the only candidate word is
the empty one. For n + 1 an accepted word is a :: t with a an allowed letter of positive count and t
accepted for (some a, Lower c a); the words are the disjoint union over a of the images of the
inductive families under List.cons a, whose cardinality is the defining sum of enumerate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_469142.main := by
  intro m n separated
  classical
  induction n with
  | zero =>
    intro last c
    by_cases hc : ∀ a, c a = 0
    · refine ⟨{[]}, fun w => ?_, ?_⟩
      · rw [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨rfl, fun a => by rw [List.count_nil, hc a], trivial⟩
        · rintro ⟨hl, -, -⟩
          exact List.length_eq_zero_iff.1 hl
      · rw [OMA.S_mo_469142.enumerate.eq_1, if_pos hc, Finset.card_singleton]
    · refine ⟨∅, fun w => ?_, ?_⟩
      · constructor
        · intro h
          exact absurd h (Finset.notMem_empty w)
        · rintro ⟨hl, hcnt, -⟩
          refine absurd (fun a => ?_) hc
          have h1 := hcnt a
          rw [List.length_eq_zero_iff] at hl
          rw [hl, List.count_nil] at h1
          exact h1.symm
      · rw [OMA.S_mo_469142.enumerate.eq_1, if_neg hc, Finset.card_empty]
  | succ n ih =>
    intro last c
    choose W hW hWc using fun a : Fin m => ih (some a) (OMA.S_mo_469142.Lower c a)
    have hL : ∀ a x, OMA.S_mo_469142.Lower c a x = if x = a then c x - 1 else c x :=
      fun _ _ => rfl
    have hdisj : ((Finset.univ.filter fun a =>
        0 < c a ∧ OMA.S_mo_469142.Allowed separated last a : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun a => (W a).image (List.cons a)) := by
      intro a _ a' _ hne
      refine Finset.disjoint_left.2 ?_
      intro w hw hw'
      obtain ⟨t1, _, h1⟩ := Finset.mem_image.1 hw
      obtain ⟨t2, _, h2⟩ := Finset.mem_image.1 hw'
      apply hne
      rw [← h2] at h1
      exact (List.cons.inj h1).1
    refine ⟨(Finset.univ.filter fun a =>
        0 < c a ∧ OMA.S_mo_469142.Allowed separated last a).biUnion
        (fun a => (W a).image (List.cons a)), fun w => ?_, ?_⟩
    · rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨a, ha, hw⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨hca, hal⟩ := (Finset.mem_filter.1 ha).2
        obtain ⟨hlen, hcnt, hsep⟩ := (hW a t).1 ht
        refine ⟨by rw [List.length_cons, hlen], fun b => ?_, ⟨hal, hsep⟩⟩
        have h1 := hcnt b
        by_cases hb : b = a
        · rw [hb] at h1 ⊢
          rw [List.count_cons_self, h1, hL, if_pos rfl]
          omega
        · rw [List.count_cons_of_ne (Ne.symm hb), h1, hL, if_neg hb]
      · rintro ⟨hlen, hcnt, hsep⟩
        cases w with
        | nil => exact absurd hlen (by simp)
        | cons a t =>
          obtain ⟨hal, hsep'⟩ := hsep
          have hca : 0 < c a := by
            have h1 := hcnt a
            rw [List.count_cons_self] at h1
            omega
          refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hca, hal⟩,
            Finset.mem_image.2 ⟨t, (hW a t).2 ⟨?_, fun b => ?_, hsep'⟩, rfl⟩⟩
          · rw [List.length_cons] at hlen
            omega
          · have h := hcnt b
            by_cases hb : b = a
            · rw [hb] at h ⊢
              rw [List.count_cons_self] at h
              rw [hL, if_pos rfl]
              omega
            · rw [List.count_cons_of_ne (Ne.symm hb)] at h
              rw [hL, if_neg hb, h]
    · rw [Finset.card_biUnion hdisj, OMA.S_mo_469142.enumerate.eq_2]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.card_image_of_injective _ List.cons_injective, hWc a]
