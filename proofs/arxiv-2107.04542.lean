import OMAStatements.S_arxiv_2107_04542
import Mathlib

/-!
Write d = p - q, so the sum of d over the whole space is 0. For an event E, the sum of d over E is
minus the sum over the complement, so twice its absolute value is at most the sum of |d| over E plus
the sum over the complement, i.e. the full L1 sum. Equality holds for E0 = the points where d is
nonnegative, where the sums of |d| over E0 and over its complement are both half the L1 sum.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_04542.main := by
  intro Ω _ p q _ _ hp hq
  classical
  have hsum : ∑ ω, (p ω - q ω) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have hE : ∀ E : Finset Ω, (∑ ω ∈ E, p ω) - ∑ ω ∈ E, q ω = ∑ ω ∈ E, (p ω - q ω) := by
    intro E
    rw [Finset.sum_sub_distrib]
  have hub : ∀ E : Finset Ω,
      |(∑ ω ∈ E, p ω) - ∑ ω ∈ E, q ω| ≤ (∑ ω, |p ω - q ω|) / 2 := by
    intro E
    rw [hE]
    have h1 : ∑ ω ∈ E, (p ω - q ω) + ∑ ω ∈ Eᶜ, (p ω - q ω) = ∑ ω, (p ω - q ω) :=
      Finset.sum_add_sum_compl E _
    have h2 : ∑ ω ∈ E, |p ω - q ω| + ∑ ω ∈ Eᶜ, |p ω - q ω| = ∑ ω, |p ω - q ω| :=
      Finset.sum_add_sum_compl E _
    have h3 : |∑ ω ∈ E, (p ω - q ω)| ≤ ∑ ω ∈ E, |p ω - q ω| :=
      Finset.abs_sum_le_sum_abs _ _
    have h4 : |∑ ω ∈ Eᶜ, (p ω - q ω)| ≤ ∑ ω ∈ Eᶜ, |p ω - q ω| :=
      Finset.abs_sum_le_sum_abs _ _
    have h5 : ∑ ω ∈ Eᶜ, (p ω - q ω) = -∑ ω ∈ E, (p ω - q ω) := by linarith
    rw [h5, abs_neg] at h4
    linarith
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Finset Ω, ∀ ω, ω ∈ E₀ ↔ 0 ≤ p ω - q ω :=
    ⟨Finset.univ.filter (fun ω => 0 ≤ p ω - q ω), fun ω => by simp⟩
  have hpos : ∑ ω ∈ E₀, (p ω - q ω) = ∑ ω ∈ E₀, |p ω - q ω| := by
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [abs_of_nonneg ((hE₀ ω).1 hω)]
  have hneg : ∑ ω ∈ E₀ᶜ, (p ω - q ω) = -∑ ω ∈ E₀ᶜ, |p ω - q ω| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hn : ¬ (0 ≤ p ω - q ω) := fun h => (Finset.mem_compl.1 hω) ((hE₀ ω).2 h)
    rw [abs_of_neg (not_le.1 hn), neg_neg]
  have h1 : ∑ ω ∈ E₀, (p ω - q ω) + ∑ ω ∈ E₀ᶜ, (p ω - q ω) = ∑ ω, (p ω - q ω) :=
    Finset.sum_add_sum_compl E₀ _
  have h2 : ∑ ω ∈ E₀, |p ω - q ω| + ∑ ω ∈ E₀ᶜ, |p ω - q ω| = ∑ ω, |p ω - q ω| :=
    Finset.sum_add_sum_compl E₀ _
  have hnn : 0 ≤ ∑ ω ∈ E₀, (p ω - q ω) := by
    rw [hpos]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨E, rfl⟩; exact hub E)
  · refine le_csSup ⟨(∑ ω, |p ω - q ω|) / 2, by rintro _ ⟨E, rfl⟩; exact hub E⟩ ⟨E₀, ?_⟩
    show |(∑ ω ∈ E₀, p ω) - ∑ ω ∈ E₀, q ω| = (∑ ω, |p ω - q ω|) / 2
    rw [hE E₀, abs_of_nonneg hnn]
    linarith
