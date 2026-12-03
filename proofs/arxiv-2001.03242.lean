import OMAStatements.S_arxiv_2001_03242
import Mathlib

/-!
If only one class i₀ carried a nonzero value, the vanishing sum would reduce to φ i₀ / e i₀ ≠ 0,
so at least two classes are nonzero. For the second bound, each term ‖φ i‖² / e i is at most
‖φ‖² and vanishes outside the nonzero classes.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_03242.main := by
  intro ι _ e φ he hφ hsum
  have hmem : ∀ i, i ∈ OMA.S_arxiv_2001_03242.nonzeroClasses φ ↔ φ i ≠ 0 := by
    intro i
    unfold OMA.S_arxiv_2001_03242.nonzeroClasses
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : 2 ≤ (OMA.S_arxiv_2001_03242.nonzeroClasses φ).card := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hφ
    have hi₀' : φ i₀ ≠ 0 := hi₀
    have hall : ∀ j, j ≠ i₀ → φ j = 0 := by
      intro j hj
      by_contra hj0
      have : 1 < (OMA.S_arxiv_2001_03242.nonzeroClasses φ).card :=
        Finset.one_lt_card.mpr ⟨j, (hmem j).mpr hj0, i₀, (hmem i₀).mpr hi₀', hj⟩
      omega
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by rw [hall j hj, zero_div])
      (fun h => absurd (Finset.mem_univ i₀) h)] at hsum
    exact div_ne_zero hi₀' (Nat.cast_ne_zero.mpr (he i₀).ne') hsum
  have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  refine max_le (by exact_mod_cast h2) ?_
  rw [div_le_iff₀ (pow_pos hpos 2)]
  calc ∑ i, ‖φ i‖ ^ 2 / (e i : ℝ)
      = ∑ i ∈ OMA.S_arxiv_2001_03242.nonzeroClasses φ, ‖φ i‖ ^ 2 / (e i : ℝ) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        have h0 : φ i = 0 := by
          by_contra h
          exact hi ((hmem i).mpr h)
        rw [h0, norm_zero, zero_pow two_ne_zero, zero_div]
    _ ≤ ∑ _i ∈ OMA.S_arxiv_2001_03242.nonzeroClasses φ, ‖φ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          (div_le_self (sq_nonneg _) (Nat.one_le_cast.mpr (he i))).trans
            (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm φ i) 2)
    _ = ((OMA.S_arxiv_2001_03242.nonzeroClasses φ).card : ℝ) * ‖φ‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
