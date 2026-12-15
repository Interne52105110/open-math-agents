import OMAStatements.S_mo_342611
import Mathlib

/-!
Reduce the genus modulo three and four separately. Bounding both elliptic
counts reduces vanishing to a small finite search. The other identities
follow by polynomial expansion.
-/

open OMA.S_mo_342611 in
theorem OMA.solution : type_of% @OMA.S_mo_342611.main := by
  have h4 (p : ℕ) (hp : isPrimeNat p) :
      ∃ k : ℤ, (p : ℤ) - 1 = 1 - kronNeg4 p + 4*k := by
    refine ⟨(p : ℤ) / 4, ?_⟩
    have := hp.1
    have h := hp.2 2 (by decide)
    unfold kronNeg4
    split_ifs <;> omega
  have h3 (p : ℕ) : ∃ k : ℤ, (p : ℤ) - 1 = -(1 - kronNeg3 p) + 3*k := by
    refine ⟨((p : ℤ) + 1 - kronNeg3 p - 1) / 3, ?_⟩
    unfold kronNeg3
    split_ifs <;> omega
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, by decide, by decide, by decide⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b x y z
    simp only [qMul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro a b x y
    constructor
    · simp [qConj]
    · simp only [qConj, qMul, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
  · intro a b x y
    simp only [qNrd, qMul]
    ring
  · intro p q hp hq hpq
    have a : 4 ∣ genusNum p q := by
      obtain ⟨k,hk⟩ := h4 p hp
      obtain ⟨l,hl⟩ := h4 q hq
      have he : ∃ t : ℤ, e2Pair p q = 2*t := by
        have h := hq.2 2 (by decide) (lt_of_le_of_lt hp.1 hpq)
        unfold e2Pair
        by_cases e : q % 4 = 1
        · exact ⟨0, by simp [kronNeg4, h, e]⟩
        · refine ⟨1 - kronNeg4 p, ?_⟩
          have eq : kronNeg4 q = -1 := by simp [kronNeg4, h, e]
          rw [eq]
          ring
      obtain ⟨t,ht⟩ := he
      unfold genusNum
      rw [hk, hl]
      refine ⟨3 + k*(1-kronNeg4 q) + l*(1-kronNeg4 p) + 4*k*l - t - e3Pair p q, ?_⟩
      unfold e2Pair at ht ⊢
      linear_combination -2 * ht
    have b : 3 ∣ genusNum p q := by
      obtain ⟨k,hk⟩ := h3 p
      obtain ⟨l,hl⟩ := h3 q
      unfold genusNum
      rw [hk, hl]
      refine ⟨4 - k*(1-kronNeg3 q) - l*(1-kronNeg3 p) + 3*k*l - e2Pair p q - e3Pair p q, ?_⟩
      unfold e3Pair
      ring
    omega
  · intro p q hp hq h
    constructor
    · intro hz
      have bound (r s : ℕ) : e2Pair r s ≤ 4 ∧ e3Pair r s ≤ 4 := by
        constructor
        · unfold e2Pair kronNeg4
          split_ifs <;> decide
        · unfold e3Pair kronNeg3
          split_ifs <;> decide
      have := bound p q
      unfold genusNum at hz
      have hp2 := hp.1
      have hq2 := hq.1
      have small : q ≤ 17 := by
        nlinarith
      have ps : p ≤ 4 := by
        by_contra! hh
        nlinarith
      have even := hq.2 2 (by decide) (by omega)
      have three := hq.2 3 (by decide)
      have four := hp.2 2 (by decide)
      have pp : p = 2 ∨ p = 3 := by omega
      have qq : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by omega
      clear * - pp qq h hz
      rcases pp with rfl|rfl <;> rcases qq with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [e2Pair,e3Pair,kronNeg4,kronNeg3] at *
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · intro x y z h
    have := sq_nonneg x
    have := sq_nonneg y
    have := sq_nonneg z
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro x y z h
    have := sq_nonneg x
    have := sq_nonneg y
    have := sq_nonneg z
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro x y z h
    have := sq_nonneg x
    have := sq_nonneg y
    have := sq_nonneg z
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro a b c x y z s t h
    dsimp [stereoConic]
    linear_combination (a*s*s+b*t*t)^2 * h
  · intro p
    simp [alInv,hypInv]
  · intro a b c d x y h
    unfold onBielliptic at h
    dsimp [onBielliptic, alInv,hypInv]
    exact ⟨by linear_combination h, by linear_combination h, by linear_combination h,
      by linear_combination x^2 * h⟩
