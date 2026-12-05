import OMAStatements.S_mo_100903
import Mathlib

/-!
The walk is the product law on paths. Every horizontal increment is at least 1, so the
horizontal position after M steps is at least M, and T p is the first k with M ≤ position;
Nat.find gives the hitting and minimality properties. For a fixed path, the inner sum over k
has only one nonzero term, at k = T p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_100903.main := by
  intro M S μ hpos
  have hsum : ∑ p : Fin M → S, ∏ i, μ (p i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin M) (s : S) => μ s)]
    have h1 : ∑ s : S, μ s = 1 := by
      have h0 := PMF.tsum_coe μ
      rwa [tsum_fintype] at h0
    simp only [h1, Finset.prod_const_one]
  have hM : ∀ p : Fin M → S, (M : ℤ) ≤ OMA.S_mo_100903.position p Prod.fst M := by
    intro p
    unfold OMA.S_mo_100903.position
    have h1 : ∀ i : Fin M, (1 : ℤ) ≤ (if i.val < M then (p i).val.1 else 0) := by
      intro i
      rw [if_pos i.isLt]
      exact hpos (p i)
    calc (M : ℤ) = ∑ _i : Fin M, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => h1 i)
  have hex : ∀ p : Fin M → S, ∃ k, (M : ℤ) ≤ OMA.S_mo_100903.position p Prod.fst k :=
    fun p => ⟨M, hM p⟩
  let T : (Fin M → S) → ℕ := fun p => Nat.find (hex p)
  have hT1 : ∀ p, (M : ℤ) ≤ OMA.S_mo_100903.position p Prod.fst (T p) :=
    fun p => Nat.find_spec (hex p)
  have hT2 : ∀ p, ∀ j < T p, OMA.S_mo_100903.position p Prod.fst j < (M : ℤ) :=
    fun p _ hj => not_le.mp (Nat.find_min (hex p) hj)
  have hT3 : ∀ p, T p ≤ M := fun p => Nat.find_min' (hex p) (hM p)
  refine ⟨PMF.ofFintype (fun p => ∏ i, μ (p i)) hsum, T, fun _ => rfl,
    fun p => ⟨hT3 p, hT1 p, hT2 p⟩, ?_⟩
  intro y
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_eq_single (T p), PMF.ofFintype_apply]
  · by_cases hy : OMA.S_mo_100903.position p Prod.snd (T p) = y
    · rw [if_pos hy.symm, if_pos ⟨hT1 p, hT2 p, hy⟩]
    · rw [if_neg (Ne.symm hy), if_neg (fun h => hy h.2.2)]
  · intro k _ hk
    rw [if_neg]
    rintro ⟨h1, h2, _⟩
    apply hk
    apply le_antisymm
    · by_contra hlt
      rw [not_le] at hlt
      exact absurd (h2 (T p) hlt) (not_lt.mpr (hT1 p))
    · exact Nat.find_min' (hex p) h1
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hT3 p))) hn
