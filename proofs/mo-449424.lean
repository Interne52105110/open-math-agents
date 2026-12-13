import OMAStatements.S_mo_449424
import Mathlib

/-!
Rearrange products using symmetry of distance. Factor out only the
nonzero common factors, keeping the other denominators unrestricted.
-/

open OMA.S_mo_449424 in
theorem OMA.solution : type_of% @OMA.S_mo_449424.main := by
  intro X Y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x y a b
    unfold crossRatio
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm (dist x a), mul_comm (dist x b)]
    · rw [dist_comm a x, dist_comm b y, dist_comm a y, dist_comm b x, mul_comm (dist y a)]
    · rw [inv_div]
  · intro x y a b d hx hy
    unfold crossRatio
    rw [div_mul_div_comm,
      show dist x a * dist y b * (dist x b * dist y d) =
        dist x a * dist y d * (dist x b * dist y b) by ring,
      show dist x b * dist y a * (dist x d * dist y b) =
        dist x d * dist y a * (dist x b * dist y b) by ring,
      mul_div_mul_right _ _ (mul_ne_zero (dist_ne_zero.mpr hx) (dist_ne_zero.mpr hy))]
  · intro f c hc h x y a b
    unfold crossRatio
    rw [h, h, h, h, mul_mul_mul_comm c (dist x a), mul_mul_mul_comm c (dist x b),
      mul_div_mul_left _ _ (mul_ne_zero hc.ne' hc.ne')]
