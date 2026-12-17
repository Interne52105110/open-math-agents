import OMAStatements.S_mo_462587
import Mathlib

/-!
Cancel the nonzero monomial and compare constant coefficients.
The remaining assertions follow from the power laws.
-/

open OMA.S_mo_462587 in
theorem OMA.solution : type_of% @OMA.S_mo_462587.main := by
  have ht : t ≠ 0 := by
    unfold t x y
    have hn (i : Bool) : (MvPowerSeries.X i : R) ≠ 0 := by
      intro h
      have he := congrArg (MvPowerSeries.coeff (R := ℂ) (Finsupp.single i 1)) h
      simp at he
    exact mul_ne_zero (hn _) (hn _)
  have hc : ∀ f : R, t ^ 2 ∣ t * f ↔ t ∣ f := by
    intro f
    rw [sq, mul_dvd_mul_iff_left ht]
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro a b ha hb
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    rw [sub_eq_iff_eq_add.mp hp, sub_eq_iff_eq_add.mp hq]
    have he : (t * p + x) * (t * q + y) = t * (t*p*q + p*y + x*q + 1) := by
      unfold t
      ring
    rw [he, hc]
    rintro ⟨r, hr⟩
    have hh := congrArg (MvPowerSeries.constantCoeff (σ := Bool) (R := ℂ)) hr
    simp [t, x, y] at hh
  · intro A _ e he n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, he, zero_mul]
  · intro A L _ r u hu label special hl n m hn hm
    rw [hl, hl (u ^ m), map_pow, map_pow, hu, zero_pow hn.ne', zero_pow hm.ne']
