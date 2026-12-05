import OMAStatements.S_mo_72255
import Mathlib

/-!
Write s = n + 1, so Gamma s = n!. Then P s = 0 iff (n! + 1)/s is an odd integer, i.e. iff
n! + 1 = (2k + 1) s for some integer k. By Wilson's theorem and its converse, s divides n! + 1
iff s is prime (s = 1 is excluded by parity), and for a prime s the quotient is odd: otherwise
n! + 1 would be even, which forces n = 1, where the quotient is 1.
-/

open Nat in
theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hreal : OMA.S_mo_72255.P ((n + 1 : ℕ) : ℝ) = 0 ↔
      ∃ k : ℤ, (n ! : ℤ) + 1 = (2 * k + 1) * ((n : ℤ) + 1) := by
    have hG : Real.Gamma ((n + 1 : ℕ) : ℝ) = n ! := by
      rw [Nat.cast_succ]
      exact Real.Gamma_nat_eq_factorial n
    have hsn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [OMA.S_mo_72255.P]
    rw [hG, Real.cos_eq_zero_iff]
    apply exists_congr
    intro k
    constructor
    · intro h
      rw [show (2 * (k : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 * (2 * k + 1) by ring] at h
      have h1 := mul_left_cancel₀ (by positivity) h
      rw [div_eq_iff hsn] at h1
      exact_mod_cast h1
    · intro h
      have h1 : (n ! : ℝ) + 1 = (2 * k + 1) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
      rw [h1, mul_div_cancel_right₀ _ hsn]
      ring
  rw [hreal]
  constructor
  · rintro ⟨k, hk⟩
    have hn : n ≠ 0 := by
      rintro rfl
      rw [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero] at hk
      omega
    rw [Nat.prime_iff_fac_equiv_neg_one (by omega), Nat.add_sub_cancel]
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n ! : ℤ) + 1) (n + 1)).2
      ⟨2 * k + 1, by rw [hk]; push_cast; ring⟩
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  · intro hp
    have hw := (Nat.prime_iff_fac_equiv_neg_one (by have := hp.two_le; omega)).1 hp
    rw [Nat.add_sub_cancel] at hw
    have hd : n + 1 ∣ n ! + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by
      push_cast
      rw [hw, neg_add_cancel])
    obtain ⟨q, hq⟩ := hd
    rcases Nat.even_or_odd q with ⟨j, hj⟩ | ⟨j, hj⟩
    · exfalso
      have h2 := hp.two_le
      rcases (show n = 1 ∨ 2 ≤ n by omega) with h1 | h1
      · subst h1
        rw [hj, Nat.factorial_one] at hq
        omega
      · obtain ⟨c, hc⟩ := Nat.dvd_factorial (by norm_num : 0 < 2) h1
        rw [hc, hj] at hq
        have : (n + 1) * (j + j) = 2 * ((n + 1) * j) := by ring
        omega
    · refine ⟨j, ?_⟩
      subst hj
      have := congrArg (Nat.cast : ℕ → ℤ) hq
      push_cast at this
      rw [this]
      ring
