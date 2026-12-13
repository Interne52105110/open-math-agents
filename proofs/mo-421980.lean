import OMAStatements.S_mo_421980
import Mathlib

/-!
Taking adjoints reverses absorption and orthogonality.
Expand the products for complements and orthogonal sums.
-/

open OMA.S_mo_421980 in
theorem OMA.solution : type_of% @OMA.S_mo_421980.main := by
  intro R _ _
  unfold projLe
  have flip (p q : R) (hp : IsProj p) (hq : IsProj q) :
      p * q = p ↔ q * p = p := by
    constructor <;> intro h <;> simpa only [star_mul, hp.2, hq.2] using congrArg star h
  refine ⟨flip, fun _ h => h.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq h k
    exact ((flip p q hp hq).mp h).symm.trans k
  · intro p q r h k
    calc
      p * r = p * q * r := by rw [h]
      _ = p := by rw [mul_assoc, k, h]
  · simp [IsProj]
  · intro p hp
    exact ⟨⟨by rw [sub_mul, one_mul, mul_sub, mul_one, hp.1, sub_self, sub_zero],
      by rw [star_sub, star_one, hp.2]⟩, sub_sub_cancel _ _⟩
  · intro p q hp hq h
    rw [mul_sub, mul_one, sub_mul, one_mul, (flip p q hp hq).mp h, sub_self, sub_zero]
  · intro p q hp hq h
    have k : q * p = 0 := by
      simpa only [star_mul, hp.2, hq.2, star_zero] using congrArg star h
    have a : p * (p + q) = p := by rw [mul_add, hp.1, h, add_zero]
    have b : q * (p + q) = q := by rw [mul_add, k, hq.1, zero_add]
    refine ⟨k, ⟨by rw [add_mul, a, b], by rw [star_add, hp.2, hq.2]⟩, a, b, ?_⟩
    intro r _ hr hs
    rw [add_mul, hr, hs]
