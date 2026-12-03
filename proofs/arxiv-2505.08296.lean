import OMAStatements.S_arxiv_2505_08296
import Mathlib

/-!
The extreme monomials lo and hi are alone in their weight classes, so the specialized
coefficients at weight lo and weight hi are plus or minus one; both weights are even, so these are
the coefficients of A at weight lo / 2 and weight hi / 2. Every nonzero coefficient A j comes from a
monomial of weight 2 j, which lies between weight lo and weight hi.
-/

open OMA.S_arxiv_2505_08296 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08296.main := by
  intro P A hspec ⟨lo, hi, hlo1, hhi1, hloE, hhiE, hext⟩
  have hwlo : Even (weight lo) := by
    unfold weight
    obtain ⟨a, ha⟩ := hloE
    exact ⟨a - lo.2, by linarith⟩
  have hwhi : Even (weight hi) := by
    unfold weight
    obtain ⟨a, ha⟩ := hhiE
    exact ⟨a - hi.2, by linarith⟩
  have hloS : lo ∈ P.support := Finsupp.mem_support_iff.mpr (by rw [hlo1]; exact one_ne_zero)
  have hhiS : hi ∈ P.support := Finsupp.mem_support_iff.mpr (by rw [hhi1]; exact one_ne_zero)
  have hcl : P.support.filter (fun p => weight p = weight lo) = {lo} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hw⟩
      by_contra hne
      have := (hext p hp).1 hne
      omega
    · rintro rfl
      exact ⟨hloS, rfl⟩
  have hch : P.support.filter (fun p => weight p = weight hi) = {hi} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hw⟩
      by_contra hne
      have := (hext p hp).2 hne
      omega
    · rintro rfl
      exact ⟨hhiS, rfl⟩
  have hAlo : (A (weight lo / 2)).natAbs = 1 := by
    have h := hspec (weight lo)
    rw [if_pos hwlo] at h
    unfold specializeCoeff at h
    rw [hcl, Finset.sum_singleton, hlo1, one_mul] at h
    rw [← h]
    split_ifs <;> simp
  have hAhi : (A (weight hi / 2)).natAbs = 1 := by
    have h := hspec (weight hi)
    rw [if_pos hwhi] at h
    unfold specializeCoeff at h
    rw [hch, Finset.sum_singleton, hhi1, one_mul] at h
    rw [← h]
    split_ifs <;> simp
  refine ⟨weight lo / 2, weight hi / 2, hAlo, hAhi, ?_⟩
  intro j hj
  have hAj : A j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have h := hspec (2 * j)
  have h2 : 2 * j / 2 = j := by omega
  rw [if_pos (even_two_mul j), h2] at h
  unfold specializeCoeff at h
  rw [← h] at hAj
  obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAj
  rw [Finset.mem_filter] at hp
  obtain ⟨hpS, hpw⟩ := hp
  have h1 : weight lo ≤ weight p := by
    by_cases hpl : p = lo
    · rw [hpl]
    · exact ((hext p hpS).1 hpl).le
  have h3 : weight p ≤ weight hi := by
    by_cases hph : p = hi
    · rw [hph]
    · exact ((hext p hpS).2 hph).le
  obtain ⟨a, ha⟩ := hwlo
  obtain ⟨c, hc⟩ := hwhi
  constructor <;> omega
