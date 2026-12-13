import OMAStatements.S_mo_161127
import Mathlib

/-!
The sign is controlled by cosine since the radius is positive.
Reflection around the midpoint negates the integrand and preserves the integral.
-/

open OMA.S_mo_161127 in
theorem OMA.solution : type_of% @OMA.S_mo_161127.main := by
  intro r d dd κ K
  have hr (x : ℝ) : 1 ≤ r x := by unfold r; linarith [Real.neg_one_le_cos x]
  have hp (x : ℝ) : 0 < r x * (1 + d x ^ 2) ^ 2 := by
    have : 0 < r x := by linarith [hr x]
    positivity
  refine ⟨hr, by simp [κ, d], by simp [κ, d], ?_, ?_, ?_⟩
  · intro x hx h
    apply div_pos _ (hp x)
    unfold dd
    rw [neg_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
  · intro x hx h
    apply div_neg_of_neg_of_pos _ (hp x)
    unfold dd
    rw [neg_neg]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hx (by linarith [Real.pi_pos])
  · let f := fun x => K x * (2 * Real.pi * r x * Real.sqrt (1 + d x ^ 2))
    have reflection : (fun x => f (Real.pi - x)) = fun x => -f x := by
      funext x
      have h1 : r x ≠ 0 := by linarith [hr x]
      have h2 : r (Real.pi - x) ≠ 0 := by linarith [hr (Real.pi - x)]
      simp only [f, K, d, dd, Real.cos_pi_sub, Real.sin_pi_sub, neg_neg]
      field_simp
    have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) f Real.pi
    rw [reflection, intervalIntegral.integral_neg, sub_self, sub_zero] at e
    change (∫ x in (0 : ℝ)..Real.pi, f x) = 0
    linarith
