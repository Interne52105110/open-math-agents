import OMAStatements.S_mo_438635
import Mathlib

/-!
Squares are nonnegative over the integers; the two conic identities are ring identities
with a case split on which coordinate vanishes; a bounded additive map takes values
2^k * c, so c = 0, and then every class comes from the constants and lifts through pull.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438635.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h
    have hx : x * x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hy : y * y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hz : z * z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    exact ⟨mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy, mul_self_eq_zero.mp hz⟩
  · intro K _ i x y z hi h hne
    refine ⟨?_, ?_⟩
    · by_cases hx : x = 0
      · by_cases hy : y = 0
        · exfalso
          subst hx hy
          rcases hne with h1 | h2 | h3
          · exact h1 rfl
          · exact h2 rfl
          · grind
        · exact Or.inr hy
      · exact Or.inl hx
    · grind
  · intro K _ u v w h hne
    by_cases hu : u = 0
    · right
      subst hu
      have hw : w = 0 := by grind
      subst hw
      refine ⟨?_, ?_⟩
      · rcases hne with h1 | h2 | h3
        · exact absurd rfl h1
        · exact h2
        · exact absurd rfl h3
      · simp only [Prod.mk.injEq]
        grind
    · left
      refine ⟨hu, ?_⟩
      rw [h]
  · intro G Bk BX BY mul d cx cy pull hd hb hker hpull b
    have hzero : ∀ g, d b g = 0 := by
      intro g
      obtain ⟨hi, lo, hbd⟩ := hb b
      have key : ∀ k : ℕ, ∃ g' : G, d b g' = 2 ^ k * d b g := by
        intro k
        induction k with
        | zero => exact ⟨g, by simp⟩
        | succ k ih =>
          obtain ⟨g', hg'⟩ := ih
          exact ⟨mul g' g', by rw [hd, hg', pow_succ]; ring⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · obtain ⟨g', hg'⟩ := key (-lo).toNat
        have h1 := (hbd g').1
        rw [hg'] at h1
        have h2 : (((-lo).toNat : ℕ) : ℤ) < 2 ^ (-lo).toNat := by
          exact_mod_cast ((-lo).toNat).lt_two_pow_self
        have h3 := Int.self_le_toNat (-lo)
        have h4 : (0 : ℤ) < 2 ^ (-lo).toNat := by positivity
        have h5 := mul_le_mul_of_nonneg_left (show d b g ≤ -1 by omega) h4.le
        linarith
      · obtain ⟨g', hg'⟩ := key hi.toNat
        have h1 := (hbd g').2
        rw [hg'] at h1
        have h2 : ((hi.toNat : ℕ) : ℤ) < 2 ^ hi.toNat := by
          exact_mod_cast (hi.toNat).lt_two_pow_self
        have h3 := Int.self_le_toNat hi
        have h4 : (0 : ℤ) < 2 ^ hi.toNat := by positivity
        have h5 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ d b g by omega) h4.le
        linarith
    obtain ⟨a, ha⟩ := hker b hzero
    exact ⟨cy a, by rw [hpull, ha]⟩
