import OMAStatements.S_mo_398191
import Mathlib

/-!
The proposed divisor is odd, so it must divide the factor n. Its size excludes this.
-/

theorem OMA.solution : type_of% @OMA.S_mo_398191.main := by
  have hd (a b : ℕ) : (∃ k : ℕ, k * a = 2 * b ∨ k * a = b) ↔ a ∣ 2 * b := by
    constructor
    · rintro ⟨k, hk | hk⟩
      · exact ⟨k, hk.symm.trans (mul_comm k a)⟩
      · exact ⟨2 * k, by rw [← hk]; ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Or.inl ((mul_comm k a).trans hk.symm)⟩
  refine ⟨⟨by decide, fun k => by omega⟩, ⟨by decide, fun k => by omega⟩,
    fun _ a b _ _ _ => hd a b, ?_⟩
  intro n m hn hm a b
  have hp : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hbig : n < a := by
    unfold a
    have := Nat.mul_le_mul_right (n - 2) hp
    omega
  have ha : a + 1 = 2 ^ m * (n - 2) := by unfold a at hbig ⊢; omega
  have hc : Nat.Coprime a 2 := by
    apply Nat.coprime_two_right.mpr
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [ht, pow_succ, mul_comm (2 ^ t), mul_assoc] at ha
    exact ⟨2 ^ t * (n - 2) - 1, by omega⟩
  refine ⟨by omega, ?_, ?_⟩
  · have hh : n * (a + 1) = (n - 2) * b := by rw [ha]; unfold b; ring
    rw [mul_add, mul_one] at hh
    omega
  · have hn' : ¬ a ∣ 2 * b := by
      intro h
      change a ∣ 2 * (2 ^ m * n) at h
      rw [← mul_assoc, ← pow_succ'] at h
      exact (not_le_of_gt hbig) (Nat.le_of_dvd (by omega)
        ((hc.pow_right (m + 1)).dvd_of_dvd_mul_left h))
    exact fun k => ⟨fun h => hn' ((hd a b).mp ⟨k, Or.inl h⟩),
      fun h => hn' ((hd a b).mp ⟨k, Or.inr h⟩)⟩
