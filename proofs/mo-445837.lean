import OMAStatements.S_mo_445837
import Mathlib

/-!
Expand the translated discriminants and eliminate the roots using their squares.
For doubling, factor the difference between the cubic and the squared tangent.
-/

open OMA.S_mo_445837 in
theorem OMA.solution : type_of% @OMA.S_mo_445837.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a b c d e he B C
    have disc : cubicDisc B C (e ^ 2) = cubicDisc a b c := by
      rw [he]
      unfold B C cubicDisc monicCubic
      ring
    refine ⟨?_, disc, ?_⟩
    · intro x
      rw [he]
      unfold B C monicCubic
      ring
    · rw [← disc]
      unfold depressedQuarticDisc cubicDisc
      ring
  · intro R _ a b c d e he B C x
    unfold ferrariResolvent
    rw [mul_pow (-8 : R), he]
    unfold B C monicCubic
    ring
  · intro S _ t u v d x y z hx hy hz
    have ht : t = d - x ^ 2 := by rw [hx]; ring
    have hu : u = d - y ^ 2 := by rw [hy]; ring
    have hv : v = d - z ^ 2 := by rw [hz]; ring
    subst t u v
    dsimp only [monicCubic, washingtonQuartic]
    refine ⟨?_, fun w => ?_, ?_⟩ <;> ring
  · intro S _ a b c x y z l m t ha hb hc ht
    unfold monicCubic at ht
    linear_combination t ^ 2 * ha + t * hb + hc - ht
  · intro k _ h2 a b c x y hy hne m d e B C
    have slope : m * (2 * y) = 3 * x ^ 2 + 2 * a * x + b :=
      div_mul_cancel₀ _ (mul_ne_zero h2 hne)
    have fac (t : k) : monicCubic a b c t - (m * (t - x) + y) ^ 2 =
        (t - x) ^ 2 * (t - d) := by
      unfold monicCubic at hy ⊢
      unfold d
      linear_combination -hy - (t - x) * slope
    refine ⟨?_, ?_, ?_⟩
    · unfold e
      rw [neg_sq]
      exact (sub_eq_zero.mp (by simpa only [sub_self, mul_zero] using fac d :
        monicCubic a b c d - (m * (d - x) + y) ^ 2 = 0)).symm
    · unfold washingtonQuartic B C e d
      linear_combination 4 * slope
    · intro t ht htx
      rw [div_pow, eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr htx))]
      linear_combination fac t - ht
