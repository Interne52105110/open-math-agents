import OMAStatements.S_mo_160050
import Mathlib

/-!
Splitting the score sum at the probed question shows that the probe (i, c) beats the baseline exactly
when the key answer of question i is c.succ. Hence decode recovers the key on the first 91 questions
(an answer 0 shows up as no improving probe), and the decoded sheet scores at least 91 > 90.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  refine ⟨by rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin], ?_⟩
  intro key
  have hsplit : ∀ (g : OMA.S_mo_160050.Sheet) (q : Fin 100), OMA.S_mo_160050.score key g =
      (if g q = key q then 1 else 0) +
        ∑ x ∈ Finset.univ.erase q, (if g x = key x then 1 else 0) := fun g q =>
    (Finset.add_sum_erase Finset.univ (fun x => if g x = key x then 1 else 0)
      (Finset.mem_univ q)).symm
  have hs : ∀ (i : Fin 91) (c : Fin 5),
      OMA.S_mo_160050.score key (OMA.S_mo_160050.probe none) <
        OMA.S_mo_160050.score key (OMA.S_mo_160050.probe (some (i, c))) ↔
      key (OMA.S_mo_160050.question i) = c.succ := by
    intro i c
    have hrest : ∑ x ∈ Finset.univ.erase (OMA.S_mo_160050.question i),
        (if OMA.S_mo_160050.probe (some (i, c)) x = key x then 1 else 0) =
        ∑ x ∈ Finset.univ.erase (OMA.S_mo_160050.question i),
        (if OMA.S_mo_160050.probe none x = key x then 1 else 0) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hne := Finset.ne_of_mem_erase hx
      have h0 : OMA.S_mo_160050.probe (some (i, c)) x = 0 := by
        rw [OMA.S_mo_160050.probe]
        exact Function.update_of_ne hne _ _
      rw [h0]
      rfl
    have hq1 : OMA.S_mo_160050.probe (some (i, c)) (OMA.S_mo_160050.question i) = c.succ := by
      rw [OMA.S_mo_160050.probe]
      exact Function.update_self _ _ _
    have hq0 : OMA.S_mo_160050.probe none (OMA.S_mo_160050.question i) = 0 := rfl
    rw [hsplit (OMA.S_mo_160050.probe none) (OMA.S_mo_160050.question i),
      hsplit (OMA.S_mo_160050.probe (some (i, c))) (OMA.S_mo_160050.question i), hrest, hq1, hq0]
    by_cases hk : key (OMA.S_mo_160050.question i) = c.succ
    · have h1 : ¬ ((0 : Fin 6) = key (OMA.S_mo_160050.question i)) := by
        rw [hk]
        exact (Fin.succ_ne_zero c).symm
      rw [if_neg h1, if_pos hk.symm]
      exact iff_of_true (by omega) hk
    · have h2 : ¬ (c.succ = key (OMA.S_mo_160050.question i)) := fun h => hk h.symm
      rw [if_neg h2]
      exact iff_of_false (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le _) _)) hk
  have hd : ∀ j : Fin 100, j.val < 91 →
      OMA.S_mo_160050.decode (fun p => OMA.S_mo_160050.score key (OMA.S_mo_160050.probe p)) j =
        key j := by
    intro j hj
    have hqj : OMA.S_mo_160050.question ⟨j.val, hj⟩ = j := Fin.ext rfl
    unfold OMA.S_mo_160050.decode
    rw [dif_pos hj]
    dsimp only
    split_ifs with h
    · have hm := Finset.min'_mem _ h
      rw [Finset.mem_filter] at hm
      have := (hs _ _).mp hm.2
      rw [hqj] at this
      exact this.symm
    · by_contra hne
      obtain ⟨c, hc⟩ := Fin.exists_succ_eq.mpr (Ne.symm hne)
      apply h
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, (hs _ c).mpr ?_⟩⟩
      rw [hqj]
      exact hc.symm
  have hcount : ∀ g : OMA.S_mo_160050.Sheet, OMA.S_mo_160050.score key g =
      (Finset.univ.filter fun j => g j = key j).card := by
    intro g
    unfold OMA.S_mo_160050.score
    rw [Finset.card_filter]
  rw [hcount]
  have hsub : (Finset.univ.filter fun j : Fin 100 => j.val < 91) ⊆
      (Finset.univ.filter fun j =>
        OMA.S_mo_160050.decode
          (fun p => OMA.S_mo_160050.score key (OMA.S_mo_160050.probe p)) j = key j) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ j, hd j hj.2⟩
  have hcard : (Finset.univ.filter fun j : Fin 100 => j.val < 91).card = 91 := rfl
  have := Finset.card_le_card hsub
  omega
