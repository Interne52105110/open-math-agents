import OMAStatements.S_mo_426463
import Mathlib

/-!
With `x y = -(y x)` for all elements: `(x y) z = -(z (x y)) = -((z x) y) = (x z) y = x (z y)
= -(x (y z))`, so twice a triple product vanishes; without 2-torsion a triple product is zero and
remains zero after further multiplications. With a unit, `1 = -1` gives `2 = 0`, hence
`-(y x) = y x` and the ring is commutative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  constructor
  · intro R _ h
    have key : ∀ x y z : R, x * y * z + x * y * z = 0 := by
      intro x y z
      have h1 : x * y * z = -(z * (x * y)) := h (x * y) z
      have h2 : z * x = -(x * z) := h z x
      have h3 : z * y = -(y * z) := h z y
      have h4 : z * (x * y) = x * y * z := by
        rw [← mul_assoc, h2, neg_mul, mul_assoc x z y, h3, mul_neg, neg_neg, mul_assoc]
      rw [h4] at h1
      exact eq_neg_iff_add_eq_zero.mp h1
    refine ⟨key, fun htor x y z l => ?_⟩
    have hz : x * y * z = 0 := htor _ (key x y z)
    rw [hz]
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons, zero_mul]
      exact ih
  · intro R _ h
    have h1 : (1 : R) = -1 := by
      have h0 := h 1 1
      rwa [mul_one] at h0
    have h2 : (2 : R) = 0 := by
      rw [← one_add_one_eq_two]
      exact eq_neg_iff_add_eq_zero.mp h1
    refine ⟨h2, fun x y => ?_⟩
    have h3 : y * x + y * x = 0 := by
      rw [← two_mul, h2, zero_mul]
    exact (h x y).trans (neg_eq_of_add_eq_zero_left h3)
