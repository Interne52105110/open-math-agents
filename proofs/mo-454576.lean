import OMAStatements.S_mo_454576
import Mathlib

/-!
For fixed m the collision count of a subset s of the m distinguished positions depends only on
k = |s|, through k(k-1)/2 + (m-k)(m-k-1)/2, and this quadratic takes each value for at most two
values of k, namely k and m - k. So the subsets counted for a given word w lie in the union of
two layers of the Boolean lattice, each of size at most the central binomial coefficient. Summing
the bound 2 * choose m (m/2) over the L^(n-m) words w gives the claim.
-/

private lemma mo_454576_arith (m a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (h : a.choose 2 + (m - a).choose 2 = b.choose 2 + (m - b).choose 2) :
    a = b ∨ a = m - b := by
  have hq : ((a.choose 2 : ℕ) : ℚ) + (((m - a).choose 2 : ℕ) : ℚ)
      = ((b.choose 2 : ℕ) : ℚ) + (((m - b).choose 2 : ℕ) : ℚ) := by exact_mod_cast h
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two,
    Nat.cast_sub ha, Nat.cast_sub hb] at hq
  have hprod : ((a : ℚ) - b) * ((a : ℚ) + b - m) = 0 := by linear_combination hq
  rcases mul_eq_zero.mp hprod with h1 | h1
  · left
    have h2 : (a : ℚ) = b := by linarith
    exact_mod_cast h2
  · right
    have h2 : (a : ℚ) + b = m := by linarith
    have h3 : a + b = m := by exact_mod_cast h2
    omega

private lemma mo_454576_count (m c N : ℕ) :
    (Finset.univ.filter (fun s : Finset (Fin m) =>
      c + s.card.choose 2 + (m - s.card).choose 2 = N)).card ≤ 2 * m.choose (m / 2) := by
  have hk : ∃ k : ℕ, ∀ s : Finset (Fin m),
      c + s.card.choose 2 + (m - s.card).choose 2 = N → s.card = k ∨ s.card = m - k := by
    by_cases hex : ∃ s₀ : Finset (Fin m), c + s₀.card.choose 2 + (m - s₀.card).choose 2 = N
    · obtain ⟨s₀, hs₀⟩ := hex
      refine ⟨s₀.card, fun s hs => ?_⟩
      have hcard : ∀ t : Finset (Fin m), t.card ≤ m := fun t => by
        have h := Finset.card_le_univ t
        rwa [Fintype.card_fin] at h
      exact mo_454576_arith m s.card s₀.card (hcard s) (hcard s₀) (by omega)
    · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ hex⟩
  obtain ⟨k, hk⟩ := hk
  have hsub : Finset.univ.filter (fun s : Finset (Fin m) =>
      c + s.card.choose 2 + (m - s.card).choose 2 = N) ⊆
      Finset.powersetCard k Finset.univ ∪ Finset.powersetCard (m - k) Finset.univ := by
    intro s hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
    rcases hk s hs.2 with h | h
    · exact Or.inl ⟨Finset.subset_univ s, h⟩
    · exact Or.inr ⟨Finset.subset_univ s, h⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.powersetCard k (Finset.univ : Finset (Fin m)))
    (Finset.powersetCard (m - k) Finset.univ)
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at h2
  have h3 := Nat.choose_le_middle k m
  have h4 := Nat.choose_le_middle (m - k) m
  omega

theorem OMA.solution : type_of% @OMA.S_mo_454576.main := by
  intro n L N
  unfold OMA.S_mo_454576.assignmentCount
  apply Finset.sum_le_sum
  intro m _
  apply Nat.mul_le_mul_left
  calc ∑ w : Fin (n - m) → Fin L, (Finset.univ.filter (fun s : Finset (Fin m) =>
        OMA.S_mo_454576.otherPairs w + s.card.choose 2 + (m - s.card).choose 2 = N)).card
      ≤ (Finset.univ : Finset (Fin (n - m) → Fin L)).card • (2 * m.choose (m / 2)) :=
        Finset.sum_le_card_nsmul _ _ _ (fun w _ => mo_454576_count m _ N)
    _ = L ^ (n - m) * (2 * m.choose (m / 2)) := by
        rw [smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
