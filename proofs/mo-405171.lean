import OMAStatements.S_mo_405171
import Mathlib

/-!
Cauchy's theorem detects a common prime divisor on units. Coprime powers permute units, and Frobenius is injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_405171.main := by
  intro F _ _
  classical
  constructor
  · intro d hd
    rw [← Nat.card_eq_fintype_card, ← Nat.card_units]
    constructor
    · intro hs
      have hi := Finite.injective_iff_surjective.mpr hs
      by_contra h
      obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd (show d.gcd (Nat.card Fˣ) ≠ 1 from h)
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) p
        (hp'.trans (Nat.gcd_dvd_right _ _))
      have e : u ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp
        (by rw [hu]; exact hp'.trans (Nat.gcd_dvd_left _ _))
      have u1 : u = 1 := Units.ext (hi (show (u : F) ^ d = (1 : F) ^ d by
        rw [one_pow, ← Units.val_pow_eq_pow_val, e, Units.val_one]))
      exact hp.ne_one (hu.symm.trans (by rw [u1, orderOf_one]))
    · intro h x
      by_cases hx : x = 0
      · exact ⟨0, by simp [hx, Nat.ne_of_gt hd]⟩
      obtain ⟨u, hu⟩ := (powCoprime h.symm).surjective (Units.mk0 x hx)
      exact ⟨u, by simpa using congrArg Units.val (show u ^ d = Units.mk0 x hx from hu)⟩
  · intro p _ _
    exact Finite.injective_iff_bijective.mp (frobenius F p).injective
