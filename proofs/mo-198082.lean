import OMAStatements.S_mo_198082
import Mathlib

/-!
Standard greedy argument. By diminishing returns and monotonicity,
f O ≤ f (S i ∪ O) ≤ f (S i) + Σ_{o ∈ O} (f (insert o (S i)) - f (S i)) ≤ f (S i) + k * gain_i,
so the gap f O - f (S i) shrinks by a factor (1 - 1/k) at every step; part 2 is part 1 at i = k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hsub : ∀ T : Finset X, ∀ i,
      f (S i ∪ T) ≤ f (S i) + ∑ o ∈ T, (f (insert o (S i)) - f (S i)) := by
    intro T i
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T haT ih =>
      rw [Finset.sum_insert haT, Finset.union_insert]
      have hnn : 0 ≤ f (insert a (S i)) - f (S i) :=
        sub_nonneg.2 (mf (Finset.subset_insert _ _))
      by_cases ha : a ∈ S i ∪ T
      · rw [Finset.insert_eq_of_mem ha]
        linarith
      · have := dr (S i) (S i ∪ T) Finset.subset_union_left a ha
        linarith
  have key : ∀ i, f O - f (S i) ≤ k * (f (S (i+1)) - f (S i)) := by
    intro i
    have h1 : f O ≤ f (S i ∪ O) := mf Finset.subset_union_right
    have h2 : ∑ o ∈ O, (f (insert o (S i)) - f (S i)) ≤ ∑ _o ∈ O, (f (S (i+1)) - f (S i)) :=
      Finset.sum_le_sum fun o _ => best i o
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hg : 0 ≤ f (S (i+1)) - f (S i) := by
      rw [step]
      exact sub_nonneg.2 (mf (Finset.subset_insert _ _))
    have hc' : (O.card : ℝ) ≤ k := by exact_mod_cast hc
    have h3 := mul_le_mul_of_nonneg_right hc' hg
    linarith [hsub O i]
  have part1 : ∀ i, f O - f (S i) ≤ (1 - 1/(k : ℝ))^i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hr : 0 ≤ 1 - 1/(k:ℝ) := by
        rw [sub_nonneg, div_le_one hk']
        exact_mod_cast hk
      have hstep : f O - f (S (i+1)) ≤ (1 - 1/(k:ℝ)) * (f O - f (S i)) := by
        have hd : (f O - f (S i)) / k ≤ f (S (i+1)) - f (S i) := by
          rw [div_le_iff₀ hk']
          linarith [key i]
        have e : (1 - 1/(k:ℝ)) * (f O - f (S i)) = (f O - f (S i)) - (f O - f (S i))/k := by
          ring
        linarith
      calc f O - f (S (i+1)) ≤ (1 - 1/(k:ℝ)) * (f O - f (S i)) := hstep
        _ ≤ (1 - 1/(k:ℝ)) * ((1 - 1/(k:ℝ))^i * (f O - f (S 0))) :=
          mul_le_mul_of_nonneg_left ih hr
        _ = (1 - 1/(k:ℝ))^(i+1) * (f O - f (S 0)) := by ring
  refine ⟨part1, fun h0 => ?_⟩
  have := part1 k
  rw [h0] at this
  nlinarith [this]
