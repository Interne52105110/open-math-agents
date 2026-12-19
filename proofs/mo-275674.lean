import OMAStatements.S_mo_275674
import Mathlib

/-!
Part one: vanishing on the diagonal forces a = d = 0 and c = -b, so the form is b times the
determinant, which is invariant up to the factor n^2.
Part two: the norm identity gives (a^2+m^2 b^2)(c^2+n^2 d^2) = 1, so b = d = 0 and a, c = ±1;
the divisibility conditions of carries then give m ∣ n and n ∣ m.
-/

open OMA.S_mo_275674 in
theorem OMA.solution : type_of% @OMA.S_mo_275674.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d
    constructor
    · intro h
      have h1 := h 1 0
      have h2 := h 0 1
      have h3 := h 1 1
      unfold form at h1 h2 h3
      refine ⟨b, fun x y u v => ?_, fun n x y u v => ?_⟩
      · unfold form
        linear_combination (x*u - y*u)*h1 + (y*v - y*u)*h2 + (y*u)*h3
      · unfold form
        linear_combination (n^4*y*v - n^2*x*u)*h1 + (x*u - n^2*y*v)*h2 +
          (-n^2*(x*v+y*u))*(h3-h1-h2)
    · rintro ⟨k, hk, -⟩ x y
      rw [hk]
      ring
  · intro n m a b c d hn hm h1 h2 e1 e2
    obtain ⟨_, v, -, hv⟩ := h1 0 1
    obtain ⟨_, w, -, hw⟩ := h2 0 1
    have key : (a^2+m^2*b^2)*(c^2+n^2*d^2) = 1 := by
      linear_combination (a*c - m*b*n*d + 1)*e1 + (a*n*d + m*b*c)*e2
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' key with ⟨hA, hB⟩ | ⟨hA, _⟩
    · have hb2 : b^2 ≤ 0 := by
        nlinarith [sq_nonneg a, mul_nonneg (mul_nonneg (sub_nonneg.2 hm)
          (by linarith : (0:ℤ) ≤ m+2)) (sq_nonneg b)]
      have hd2 : d^2 ≤ 0 := by
        nlinarith [sq_nonneg c, mul_nonneg (mul_nonneg (sub_nonneg.2 hn)
          (by linarith : (0:ℤ) ≤ n+2)) (sq_nonneg d)]
      have hb : b = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp
        (le_antisymm hb2 (sq_nonneg b))
      have hd : d = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp
        (le_antisymm hd2 (sq_nonneg d))
      subst hb hd
      have ha : a^2 = 1 := by linarith
      have hc : c^2 = 1 := by linarith
      have dmn : m ∣ n := ⟨a*v, by linear_combination a*hv - n*ha⟩
      have dnm : n ∣ m := ⟨c*w, by linear_combination c*hw - m*hc⟩
      exact Int.dvd_antisymm (by omega) (by omega) dnm dmn
    · nlinarith [sq_nonneg a, sq_nonneg (m*b)]
