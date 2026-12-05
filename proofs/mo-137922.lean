import OMAStatements.S_mo_137922
import Mathlib

/-!
Weight the edges of the last tour 1 and all other edges 2. Every tour has exactly n edges (the map
i ↦ s(p i, p (i+1)) is injective since n ≥ 3), so any other tour, which is not contained in the last
one, costs strictly more. The counting part: the fibers of π ↦ π (last m) all have the same size
(left multiplication by a swap), so the event π (last m) < last m has m of the m+1 fibers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_137922.main := by
  intro n m hn hm e
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 4 := ⟨n - 4, by omega⟩
  have hr : ∀ i : Fin (l + 4), finRotate (l + 4) i = i + 1 := fun i => finRotate_apply i
  have hinj : ∀ p : Equiv.Perm (Fin (l + 4)),
      Function.Injective (fun i => s(p i, p (finRotate (l + 4) i))) := by
    intro p i j h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact p.injective h1
    · exfalso
      have e1 := p.injective h1
      have e2 := p.injective h2
      rw [hr] at e1 e2
      rw [e1] at e2
      have h0 : (1 + 1 : Fin (l + 4)) = 0 :=
        add_left_cancel (a := j) (by rw [add_zero, ← add_assoc]; exact e2)
      have h3 : ((1 + 1 : Fin (l + 4)) : ℕ) = 2 := by
        rw [Fin.val_add, Fin.val_one]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h0] at h3
      exact absurd h3 (by simp)
  have hcard : ∀ p : Equiv.Perm (Fin (l + 4)), (OMA.S_mo_137922.cycleEdges (l + 4) p).card = l + 4 := by
    intro p
    unfold OMA.S_mo_137922.cycleEdges
    rw [Finset.card_image_of_injective _ (hinj p), Finset.card_univ, Fintype.card_fin]
  have htour : ∀ t : OMA.S_mo_137922.Tour (l + 4), t.val.card = l + 4 := by
    intro t
    obtain ⟨p, hp⟩ := t.property
    rw [← hp]
    exact hcard p
  refine ⟨fun a => if a ∈ (e (Fin.last m)).val then 1 else 2, fun a => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : a ∈ (e (Fin.last m)).val
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)
  · have hne : (e i).val ≠ (e (Fin.last m)).val := fun h => hi (e.injective (Subtype.ext h))
    have hns : ¬ (e i).val ⊆ (e (Fin.last m)).val := fun hs =>
      hne (Finset.eq_of_subset_of_card_le hs (by rw [htour, htour]))
    obtain ⟨a0, ha0, ha0'⟩ := Finset.not_subset.1 hns
    simp only [OMA.S_mo_137922.cost]
    have h1 : ∑ a ∈ (e (Fin.last m)).val, (if a ∈ (e (Fin.last m)).val then 1 else 2)
        = ∑ a ∈ (e (Fin.last m)).val, 1 := Finset.sum_congr rfl fun a ha => if_pos ha
    have h2 : ∑ a ∈ (e (Fin.last m)).val, (1 : ℕ) = ∑ a ∈ (e i).val, 1 := by
      rw [Finset.sum_const, Finset.sum_const, htour, htour]
    rw [h1, h2]
    exact Finset.sum_lt_sum (fun a _ => by by_cases h : a ∈ (e (Fin.last m)).val <;> simp [h])
      ⟨a0, ha0, by simp [ha0']⟩
  · show 0 < (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) < Fin.last m)).card ∧
      (m + 1) * (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) < Fin.last m)).card = m * Fintype.card (Equiv.Perm (Fin (m + 1)))
    obtain ⟨N, hN⟩ : ∃ N, (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = Fin.last m)).card = N := ⟨_, rfl⟩
    have hfib : ∀ k : Fin (m + 1), (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = k)).card = N := by
      intro k
      rw [← hN]
      apply Finset.card_nbij' (fun π => Equiv.swap k (Fin.last m) * π)
        (fun π => Equiv.swap k (Fin.last m) * π)
      · intro π hπ
        rw [Finset.mem_coe, Finset.mem_filter] at hπ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.Perm.mul_apply, hπ.2, Equiv.swap_apply_left]
      · intro π hπ
        rw [Finset.mem_coe, Finset.mem_filter] at hπ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.Perm.mul_apply, hπ.2, Equiv.swap_apply_right]
      · intro π _
        simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
      · intro π _
        simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have htot : Fintype.card (Equiv.Perm (Fin (m + 1))) = (m + 1) * N := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m)) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcm : (Finset.univ.filter (fun k : Fin (m + 1) => k < Fin.last m)).card = m := by
      have : Finset.univ.filter (fun k : Fin (m + 1) => k < Fin.last m)
          = Finset.univ.erase (Fin.last m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact Fin.lt_last_iff_ne_last
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
    have hE : (Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) < Fin.last m)).card = m * N := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m))
        (t := Finset.univ.filter (fun k : Fin (m + 1) => k < Fin.last m))
        (fun π hπ => by
          rw [Finset.mem_coe, Finset.mem_filter] at hπ ⊢
          exact ⟨Finset.mem_univ _, hπ.2⟩)]
      rw [show m * N = ∑ _k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k < Fin.last m), N by
        rw [Finset.sum_const, hcm, smul_eq_mul]]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [← hfib k]
      congr 1
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hk, h⟩⟩
    refine ⟨?_, by rw [hE, htot]; ring⟩
    rw [hE]
    refine Nat.mul_pos (by omega) ?_
    rw [← hN]
    exact Finset.card_pos.2 ⟨1, by simp⟩
