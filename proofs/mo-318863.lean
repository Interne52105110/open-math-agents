import OMAStatements.S_mo_318863
import Mathlib

/-!
If the family is empty every weight vanishes, and if it contains the empty set it is the
singleton of the empty set and only that set has weight one. Otherwise the ground set is
nonempty and the Ahlswede-Zhang identity says that the sum of the normalised cardinalities of
the truncated infima equals one. Each weight is bounded by the corresponding term: for a member
of the antichain the truncated infimum is the set itself, and for a free face it is the unique
member below it, which has one element less.
-/

private lemma mo_318863_truncatedInf_eq {n : ℕ} [DecidableLE (Finset (Fin n))]
    (A : Finset (Finset (Fin n))) (s t : Finset (Fin n)) (ht : t ∈ A) (hts : t ⊆ s)
    (huniq : ∀ u ∈ A, u ⊆ s → u = t) : Finset.truncatedInf A s = t := by
  have hmem : s ∈ upperClosure (A : Set (Finset (Fin n))) := mem_upperClosure.2 ⟨t, ht, hts⟩
  rw [Finset.truncatedInf_of_mem hmem]
  apply le_antisymm
  · exact Finset.inf'_le id (Finset.mem_filter.2 ⟨ht, hts⟩)
  · rw [Finset.le_inf'_iff]
    intro b hb
    rw [Finset.mem_filter] at hb
    exact (huniq b hb.1 hb.2).ge

theorem OMA.solution : type_of% @OMA.S_mo_318863.main := by
  intro n A hA
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have h0 : ∀ s : Finset (Fin n), OMA.S_mo_318863.weight ∅ s = 0 := by
      intro s
      unfold OMA.S_mo_318863.weight
      rw [if_neg (Finset.notMem_empty s), if_neg]
      rintro ⟨-, t, ht, -⟩
      exact Finset.notMem_empty t ht
    rw [Finset.sum_congr rfl (fun s _ => h0 s), Finset.sum_const_zero]
    exact zero_le_one
  by_cases h0 : (∅ : Finset (Fin n)) ∈ A
  · have hAe : ∀ u ∈ A, u = ∅ := fun u hu => (hA.eq h0 hu (Finset.empty_subset u)).symm
    have hw : ∀ s : Finset (Fin n),
        OMA.S_mo_318863.weight A s = if s = ∅ then 1 else 0 := by
      intro s
      unfold OMA.S_mo_318863.weight
      by_cases hs : s = ∅
      · subst hs
        rw [if_pos h0, if_pos rfl]
        simp
      · have hsA : s ∉ A := fun h => hs (hAe s h)
        rw [if_neg hsA, if_neg hs]
        by_cases hF : OMA.S_mo_318863.Free A s
        · rw [if_pos hF]
          obtain ⟨-, t, ht, -, hcard, -⟩ := hF
          have ht0 : t = ∅ := hAe t ht
          subst ht0
          have h1 : s.card = 1 := by simpa using hcard.symm
          simp [h1]
        · rw [if_neg hF]
    have hsum : ∑ s : Finset (Fin n), OMA.S_mo_318863.weight A s = 1 := by
      rw [Finset.sum_congr rfl (fun s _ => hw s)]
      simp
    exact hsum.le
  · have hn : Nonempty (Fin n) := by
      obtain ⟨s, hs⟩ := hne
      have hs0 : s ≠ ∅ := fun h => h0 (h ▸ hs)
      obtain ⟨x, -⟩ := Finset.nonempty_iff_ne_empty.2 hs0
      exact ⟨x⟩
    have hone : AhlswedeZhang.infSum A = 1 := AhlswedeZhang.infSum_eq_one hne h0
    refine le_of_le_of_eq ?_ hone
    unfold AhlswedeZhang.infSum
    apply Finset.sum_le_sum
    intro s _
    unfold OMA.S_mo_318863.weight
    rw [Fintype.card_fin]
    by_cases hs : s ∈ A
    · rw [if_pos hs]
      refine le_of_eq ?_
      have hs0 : s ≠ ∅ := fun h => h0 (h ▸ hs)
      have hpos : (0 : ℚ) < s.card := by
        exact_mod_cast (Finset.nonempty_iff_ne_empty.2 hs0).card_pos
      rw [Finset.truncatedInf_of_isAntichain hA hs, div_mul_cancel_left₀ hpos.ne']
    · rw [if_neg hs]
      by_cases hF : OMA.S_mo_318863.Free A s
      · rw [if_pos hF]
        obtain ⟨-, t, ht, hts, hcard, huniq⟩ := hF
        refine le_of_eq ?_
        have hc : s.card - 1 = t.card := by omega
        rw [mo_318863_truncatedInf_eq A s t ht hts huniq, hc]
      · rw [if_neg hF]
        positivity
