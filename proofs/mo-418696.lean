import OMAStatements.S_mo_418696
import Mathlib

/-!
With u = s t and v = t s (isometries with star u * v = 0), the self-adjoint involution
Q = u v* + v u* + (1 - u u* - v v*) satisfies Q v = u. A central q with s t = q (t s) gives,
after multiplying by v* on the left, q = 0, hence s t = 0, contradicting star u * u = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_418696.main := by
  intro R _ _ _ s t hs ht hst
  have hts : star t * s = 0 := by
    have := congrArg star hst
    rwa [star_mul, star_star, star_zero] at this
  have h1 : ∀ x : R, star s * (s * x) = x := fun x => by rw [← mul_assoc, hs, one_mul]
  have h2 : ∀ x : R, star t * (t * x) = x := fun x => by rw [← mul_assoc, ht, one_mul]
  have h3 : ∀ x : R, star s * (t * x) = 0 := fun x => by rw [← mul_assoc, hst, zero_mul]
  have h4 : ∀ x : R, star t * (s * x) = 0 := fun x => by rw [← mul_assoc, hts, zero_mul]
  refine ⟨⟨s * t * star (t * s) + t * s * star (s * t)
      + (1 - s * t * star (s * t) - t * s * star (t * s)), ?_, ?_, ?_⟩, ?_⟩
  · simp only [star_add, star_sub, star_mul, star_star, star_one, mul_assoc]
    abel
  · simp only [star_mul, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc,
      h1, h2, h3, h4, mul_zero, add_zero, sub_zero, zero_add]
    abel
  · simp only [star_mul, add_mul, sub_mul, one_mul, mul_assoc, h2, h3, hs,
      mul_zero, mul_one, add_zero, sub_zero]
    abel
  · rintro ⟨q, hq, h⟩
    have h' : s * t = q * (t * s) := sub_eq_zero.mp h
    have hq0 : q = 0 := by
      have e : star s * (star t * (s * t)) = star s * (star t * (q * (t * s))) := by rw [h']
      rw [← mul_assoc (star t) s t, hts, zero_mul, mul_zero] at e
      rw [← mul_assoc (star t) q, ← hq (star t), mul_assoc q, ← mul_assoc (star t) t s, ht,
        one_mul, ← mul_assoc, ← hq, mul_assoc, hs, mul_one] at e
      exact e.symm
    rw [hq0, zero_mul] at h'
    have e : star t * (star s * (s * t)) = 1 := by rw [← mul_assoc (star s), hs, one_mul, ht]
    rw [h', mul_zero, mul_zero] at e
    exact zero_ne_one e
