import OMAStatements.S_mo_336383
import Mathlib

/-!
List every nonempty block sum and bound the size of its image.
At length four, covering ten values would force distinct sums totaling
55, although every entry occurs an even number of times.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336383.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · refine ⟨[1], rfl, by simp, ?_⟩
      intro m hm hn
      interval_cases m
      · exact ⟨0, 1, by decide⟩
    · rintro n ⟨A, h, _, good⟩
      by_contra! hn
      obtain ⟨a, taila, rfl, ha⟩ := List.length_eq_succ_iff.mp h
      have he := List.length_eq_zero_iff.mp ha
      subst taila
      let L : List ℕ := [a]
      have sub : Finset.Icc 1 2 ⊆ L.toFinset := by
        intro m hm
        obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
        obtain ⟨i, j, hij, hj, eq⟩ := good m lo (hi.trans hn)
        change j ≤ 1 at hj
        have hi' : i < 1 := hij.trans_le hj
        apply List.mem_toFinset.mpr
        subst m
        interval_cases i
        interval_cases j
        · exact List.mem_cons.mpr (Or.inl rfl)
      have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
      exact (by decide : ¬ (Finset.Icc 1 2 : Finset ℕ).card ≤ 1) hc
  · constructor
    · refine ⟨[1, 2], rfl, by simp, ?_⟩
      intro m hm hn
      interval_cases m
      · exact ⟨0, 1, by decide⟩
      · exact ⟨1, 2, by decide⟩
      · exact ⟨0, 2, by decide⟩
    · rintro n ⟨A, h, _, good⟩
      by_contra! hn
      obtain ⟨a, taila, rfl, ha⟩ := List.length_eq_succ_iff.mp h
      obtain ⟨b, tailb, rfl, hb⟩ := List.length_eq_succ_iff.mp ha
      have he := List.length_eq_zero_iff.mp hb
      subst tailb
      let L : List ℕ := [a, a + (b), b]
      have sub : Finset.Icc 1 4 ⊆ L.toFinset := by
        intro m hm
        obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
        obtain ⟨i, j, hij, hj, eq⟩ := good m lo (hi.trans hn)
        change j ≤ 2 at hj
        have hi' : i < 2 := hij.trans_le hj
        apply List.mem_toFinset.mpr
        subst m
        interval_cases i <;> interval_cases j
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
      have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
      exact (by decide : ¬ (Finset.Icc 1 4 : Finset ℕ).card ≤ 3) hc
  · constructor
    · refine ⟨[1, 3, 2], rfl, by simp, ?_⟩
      intro m hm hn
      interval_cases m
      · exact ⟨0, 1, by decide⟩
      · exact ⟨2, 3, by decide⟩
      · exact ⟨1, 2, by decide⟩
      · exact ⟨0, 2, by decide⟩
      · exact ⟨1, 3, by decide⟩
      · exact ⟨0, 3, by decide⟩
    · rintro n ⟨A, h, _, good⟩
      by_contra! hn
      obtain ⟨a, taila, rfl, ha⟩ := List.length_eq_succ_iff.mp h
      obtain ⟨b, tailb, rfl, hb⟩ := List.length_eq_succ_iff.mp ha
      obtain ⟨c, tailc, rfl, hc⟩ := List.length_eq_succ_iff.mp hb
      have he := List.length_eq_zero_iff.mp hc
      subst tailc
      let L : List ℕ := [a, a + (b), a + (b + (c)), b, b + (c), c]
      have sub : Finset.Icc 1 7 ⊆ L.toFinset := by
        intro m hm
        obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
        obtain ⟨i, j, hij, hj, eq⟩ := good m lo (hi.trans hn)
        change j ≤ 3 at hj
        have hi' : i < 3 := hij.trans_le hj
        apply List.mem_toFinset.mpr
        subst m
        interval_cases i <;> interval_cases j
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
      have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
      exact (by decide : ¬ (Finset.Icc 1 7 : Finset ℕ).card ≤ 6) hc
  · constructor
    · refine ⟨[1, 1, 4, 3], rfl, by simp, ?_⟩
      intro m hm hn
      interval_cases m
      · exact ⟨0, 1, by decide⟩
      · exact ⟨0, 2, by decide⟩
      · exact ⟨3, 4, by decide⟩
      · exact ⟨2, 3, by decide⟩
      · exact ⟨1, 3, by decide⟩
      · exact ⟨0, 3, by decide⟩
      · exact ⟨2, 4, by decide⟩
      · exact ⟨1, 4, by decide⟩
      · exact ⟨0, 4, by decide⟩
    · rintro n ⟨A, h, _, good⟩
      by_contra! hn
      obtain ⟨a, taila, rfl, ha⟩ := List.length_eq_succ_iff.mp h
      obtain ⟨b, tailb, rfl, hb⟩ := List.length_eq_succ_iff.mp ha
      obtain ⟨c, tailc, rfl, hc⟩ := List.length_eq_succ_iff.mp hb
      obtain ⟨d, taild, rfl, hd⟩ := List.length_eq_succ_iff.mp hc
      have he := List.length_eq_zero_iff.mp hd
      subst taild
      let L : List ℕ := [a, a + (b), a + (b + (c)), a + (b + (c + (d))), b, b + (c), b + (c + (d)), c, c + (d), d]
      have sub : Finset.Icc 1 10 ⊆ L.toFinset := by
        intro m hm
        obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
        obtain ⟨i, j, hij, hj, eq⟩ := good m lo (hi.trans hn)
        change j ≤ 4 at hj
        have hi' : i < 4 := hij.trans_le hj
        apply List.mem_toFinset.mpr
        subst m
        interval_cases i <;> interval_cases j
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
      have hcard : (Finset.Icc 1 10 : Finset ℕ).card = 10 := by decide
      have le : L.length ≤ (Finset.Icc 1 10 : Finset ℕ).card := hcard.ge
      have hs := Finset.eq_of_subset_of_card_le sub ((List.toFinset_card_le L).trans le)
      have hd : L.dedup = L := by
        apply (List.dedup_sublist L).eq_of_length_le
        rw [← List.card_toFinset, ← hs]
        exact le
      have nod : L.Nodup := hd ▸ List.nodup_dedup L
      have total : (Finset.Icc 1 10 : Finset ℕ).sum id = 55 := by decide
      rw [hs, List.sum_toFinset id nod] at total
      simp [L] at total
      omega
