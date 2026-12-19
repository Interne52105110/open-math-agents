import OMAStatements.S_mo_500209
import Mathlib

/-!
A nonzero coordinate would make the product a rational square. Evaluate the nonnegative form along the minimizing direction, handling zero leading coefficient separately.
-/

open OMA.S_mo_500209 in
theorem OMA.solution : type_of% @OMA.S_mo_500209.main := by
  refine ⟨⟨0,1,by norm_num,by norm_num⟩,?_,?_⟩
  · have aux (u v p q : ℚ) (hn : ¬ IsSquare (u*v)) (ht : Test u v p q) :
        p = 0 ∧ q = 0 := by
      have zero (x y : ℚ) (h : x*x = u*v*(y*y)) : y = 0 := by
        by_contra hy
        apply hn
        refine ⟨x/y,?_⟩
        rw [div_mul_div_comm,h,mul_div_cancel_right₀ _ (mul_ne_zero hy hy)]
      obtain ⟨r,s,hr,hs⟩ := ht
      exact ⟨zero _ _ hs,zero _ _ hr⟩
    intro p q h
    rcases h with h|h|h
    · exact aux 1 3 p q (by norm_num) h
    · exact aux 2 1 p q (by norm_num) h
    · exact aux 2 3 p q (by norm_num) h
  · intro a b m n D hd
    have h (x y z : ℤ) : 0 ≤ a*(x*x+y*y) + b*z*z - 2*z*(m*x+n*y) := by
      have e := hd x y z
      unfold degree at e
      omega
    have ha : 0 ≤ a := by simpa using h 1 0 0
    rcases ha.eq_or_lt with he|he
    · subst a
      have hb : 0 ≤ b := by simpa using h 0 0 1
      have e := h ((b+1)*m) ((b+1)*n) 1
      have hh := mul_nonneg hb (sq_nonneg m)
      have hk := mul_nonneg hb (sq_nonneg n)
      by_cases hm : m = 0
      · by_cases hn : n = 0
        · simp [hm,hn]
        · have : 1 ≤ n^2 := by rcases lt_or_gt_of_ne hn with hn|hn <;> nlinarith
          nlinarith [mul_le_mul_of_nonneg_left this hb]
      · have : 1 ≤ m^2 := by rcases lt_or_gt_of_ne hm with hm|hm <;> nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hb]
    · have hp : 0 ≤ a * (a*b-m*m-n*n) := by linarith [h m n a]
      exact mul_nonneg (by decide) (nonneg_of_mul_nonneg_right hp he)
