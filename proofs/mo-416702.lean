import OMAStatements.S_mo_416702
import Mathlib

/-!
The infimum is `0`, so the statement fails (take `c = 1 / 2`). Every threshold is a supremum of
nonnegative reals, hence nonnegative. For the section `s = (X - 0) ^ m` of degree `m`, the boundary
at the point `0` is `m + c`, so every admissible `t` satisfies `t * (m + c) ≤ 1` and the threshold
is at most `1 / m`. Letting `m` grow contradicts positivity of the infimum.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416702.main) := by
  intro h
  have hpos := h (1 / 2) (by norm_num) (by norm_num)
  have hnn : ∀ t ∈ OMA.S_mo_416702.thresholds (1 / 2), (0 : ℝ) ≤ t := by
    rintro t ⟨m, s, -, -, -, rfl⟩
    exact Real.sSup_nonneg fun x hx => hx.1
  have hbdd : BddBelow (OMA.S_mo_416702.thresholds (1 / 2)) := ⟨0, hnn⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / sInf (OMA.S_mo_416702.thresholds (1 / 2)))
  have hm0 : (0 : ℝ) < m := lt_trans (one_div_pos.mpr hpos) hm
  obtain ⟨s, hs⟩ : ∃ s : Polynomial ℂ, s = (Polynomial.X - Polynomial.C 0) ^ m := ⟨_, rfl⟩
  have hmem : OMA.S_mo_416702.threshold (OMA.S_mo_416702.boundary (1 / 2) m s) ∈
      OMA.S_mo_416702.thresholds (1 / 2) := by
    unfold OMA.S_mo_416702.thresholds
    refine ⟨m, s, ?_, ?_, ?_, rfl⟩
    · exact_mod_cast hm0
    · rw [hs]
      exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 0)
    · exact le_of_eq (by
        rw [hs, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])
  have h1 := csInf_le hbdd hmem
  have h2 : OMA.S_mo_416702.threshold (OMA.S_mo_416702.boundary (1 / 2) m s) ≤ 1 / (m : ℝ) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨ht0, ht⟩
    have h3 := ht (some 0)
    have e2 : OMA.S_mo_416702.sectionDivisor m s (some 0) = m := by
      rw [hs]
      exact Polynomial.rootMultiplicity_X_sub_C_pow 0 m
    have e : OMA.S_mo_416702.boundary (1 / 2) m s (some 0) = (m : ℝ) + 1 / 2 := by
      unfold OMA.S_mo_416702.boundary
      rw [if_pos rfl, e2]
    rw [e] at h3
    rw [le_div_iff₀ hm0]
    nlinarith
  have h4 : 1 / (m : ℝ) < sInf (OMA.S_mo_416702.thresholds (1 / 2)) := by
    rw [div_lt_iff₀ hm0]
    rw [div_lt_iff₀ hpos] at hm
    linarith
  linarith
