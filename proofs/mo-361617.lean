import OMAStatements.S_mo_361617
import Mathlib

/-!
Factor inert terms as differences of squares and split traces by parity.
Cancel the nonzero factors and take a constant twist with zero dual.
-/

open OMA.S_mo_361617 in
theorem OMA.solution : type_of% @OMA.S_mo_361617.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ st d α T
    cases st with
    | split => simp [baseChangeEulerInv, twistedEulerInv, twistChar]
    | inert =>
      simp only [baseChangeEulerInv, twistedEulerInv, twistChar, eulerInv]
      induction d with
      | zero => simp [prodFin]
      | succ d ih => simp only [prodFin, ih]; ring
    | ramified =>
      have h : eulerInv d α 0 = 1 := by
        unfold eulerInv
        induction d <;> simp_all [prodFin]
      simp [baseChangeEulerInv, twistedEulerInv, twistChar, h]
  · intro F _ st d k α hk
    cases st with
    | split => simp [baseChangeTrace, twistChar, two_mul]
    | ramified => simp [baseChangeTrace, twistChar, zero_pow (show k ≠ 0 by omega)]
    | inert =>
      simp only [baseChangeTrace, twistChar]
      split
      · rw [(show Even k from Nat.even_iff.mpr (by assumption)).neg_one_pow]
        ring
      · rw [(show Odd k from Nat.odd_iff.mpr (by omega)).neg_one_pow]
        ring
  · intro F _ a b c d e f g h s hc hd ha hg hb
    rw [hc, hd, ha]
    have he : g s * b (1 - s) * (h s / g s * f (1 - s)) = h s * (b (1 - s) * f (1 - s)) := by
      field_simp
    rw [← he]
    exact ⟨fun h' => congrArg (g s * b (1 - s) * ·) h', mul_left_cancel₀ (mul_ne_zero hg hb)⟩
  · intro F _ a b c d s ha hc
    rw [div_mul_div_comm, ha, hc, div_one]
  · exact ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1,
      fun _ => 0, fun _ => 1, fun _ => 1, by simp⟩
