import OMAStatements.S_arxiv_1904_04481
import Mathlib

/-!
Swap the two sums: the total is the sum over `b` of `h_b` times the sum over the supersets `a`
of `b` of `(-1)^(|a|-|b|)`. That inner sum is `0` unless `b` is everything (a sign-reversing
involution toggles a point outside `b`), and `1` when `b = univ`. The composition with all cuts
has length `n`, hence is `Composition.ones n`, whose product of blocks is `h 1 ^ n`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04481.main := by
  intro R _ n h
  classical
  have key : ∀ b : Finset (Fin (n - 1)),
      ∑ a ∈ Finset.univ.filter (fun a => b ⊆ a), (-1 : R) ^ (a.card - b.card) =
        if b = Finset.univ then 1 else 0 := by
    intro b
    split_ifs with hb
    · subst hb
      have : Finset.univ.filter (fun a : Finset (Fin (n - 1)) => Finset.univ ⊆ a)
          = {Finset.univ} := by
        ext a
        simp [Finset.univ_subset_iff]
      rw [this, Finset.sum_singleton, Nat.sub_self, pow_zero]
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ b := by
        by_contra hc
        rw [not_exists] at hc
        exact hb (Finset.eq_univ_iff_forall.2 fun x => not_not.1 (hc x))
      refine Finset.sum_involution (fun a _ => if x ∈ a then a.erase x else insert x a)
        ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter] at ha
        have hba := Finset.card_le_card ha.2
        by_cases hxa : x ∈ a
        · have h1 : b.card ≤ (a.erase x).card :=
            Finset.card_le_card (fun y hy => Finset.mem_erase.2
              ⟨fun e => hx (by rw [← e]; exact hy), ha.2 hy⟩)
          rw [Finset.card_erase_of_mem hxa] at h1
          have h2 := Finset.card_pos.2 ⟨x, hxa⟩
          rw [if_pos hxa, Finset.card_erase_of_mem hxa]
          have : a.card - b.card = (a.card - 1 - b.card) + 1 := by omega
          rw [this, pow_succ]
          ring
        · rw [if_neg hxa, Finset.card_insert_of_notMem hxa]
          have : a.card + 1 - b.card = (a.card - b.card) + 1 := by omega
          rw [this, pow_succ]
          ring
      · intro a _ _
        by_cases hxa : x ∈ a
        · simp [hxa]
        · simp [hxa]
      · intro a ha
        rw [Finset.mem_filter] at ha ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        split_ifs
        · intro y hy
          exact Finset.mem_erase.2 ⟨fun e => hx (by rw [← e]; exact hy), ha.2 hy⟩
        · exact ha.2.trans (Finset.subset_insert x a)
      · intro a _
        by_cases hxa : x ∈ a
        · simp [hxa]
        · simp [hxa]
  have hU : OMA.S_arxiv_1904_04481.ofCuts n Finset.univ = Composition.ones n := by
    rw [Composition.eq_ones_iff_length]
    have hb : ((compositionAsSetEquiv n).symm Finset.univ).boundaries = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro i
      have hi := i.isLt
      show i ∈ ({ i : Fin n.succ | i = 0 ∨ i = Fin.last n ∨
        ∃ (j : Fin (n - 1)) (_hj : j ∈ (Finset.univ : Finset (Fin (n - 1)))),
          (i : ℕ) = j + 1 }.toFinset)
      rw [Set.mem_toFinset]
      by_cases h0 : (i : ℕ) = 0
      · exact Or.inl (Fin.ext (by simp [h0]))
      by_cases hn : (i : ℕ) = n
      · exact Or.inr (Or.inl (Fin.ext (by simp [hn])))
      · exact Or.inr (Or.inr ⟨⟨(i : ℕ) - 1, by omega⟩, Finset.mem_univ _,
          show (i : ℕ) = (i : ℕ) - 1 + 1 by omega⟩)
    show ((compositionAsSetEquiv n).symm Finset.univ).toComposition.length = n
    rw [CompositionAsSet.toComposition_length]
    show ((compositionAsSetEquiv n).symm Finset.univ).boundaries.card - 1 = n
    rw [hb, Finset.card_univ, Fintype.card_fin]
    omega
  simp only [OMA.S_arxiv_1904_04481.ribbon]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun b => Finset.univ.filter (fun a => b ⊆ a)) (by intro a b; simp)]
  simp_rw [← Finset.sum_mul, key]
  simp [hU, Composition.ones_blocks]
