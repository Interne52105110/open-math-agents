import OMAStatements.S_mo_280794
import Mathlib

/-!
Factor the transformed determinants and compare the indicial polynomials at zero and one.
Clear denominators in the gauge identity and use the coefficient recurrence for induction.
-/

open OMA.S_mo_280794 in
theorem OMA.solution : type_of% @OMA.S_mo_280794.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ x y z u v w h
    unfold wronskianP wronskianQ
    unfold wronskian at h ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -z * mul_inv_cancel₀ h
    · linear_combination -w * mul_inv_cancel₀ h
    · intro p q e f
      constructor
      · rw [eq_div_iff h]
        linear_combination x * f - u * e
      · rw [eq_div_iff h]
        linear_combination v * e - y * f
    · intro A B C D hd
      have t (a b c d : K) :
          (A*a+B*c)*(C*b+D*d) - (A*b+B*d)*(C*a+D*c) =
            (A*D-B*C)*(a*d-b*c) := by ring
      rw [t x y u v, t x z u w, t y z v w]
      exact ⟨rfl, by rw [← mul_neg]; exact mul_div_mul_left _ _ hd, mul_div_mul_left _ _ hd⟩
  · intro K _ _ a b c d e f A B X Y Z h i j
    unfold indicialPoly at h i j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h 1 - h 0 + i 1 - i 0 + j 1 - j 0
    · linear_combination h 1 - h 0
    · linear_combination i 1 - i 0
    · linear_combination h 0
    · linear_combination i 0
    · linear_combination j 0 - h 0 - i 0
  · intro K _ a b c d e f z u v w h hz ho
    have hn := sub_ne_zero.mpr ho
    have hf : f = 1 - a - b - c - d - e := by linear_combination h
    subst f
    dsimp only [gaugeLogDeriv, gaugeLogDeriv', riemannP, riemannQ]
    field_simp
    ring
  · intro K _ _ a b c hc
    have hn (n : ℕ) : ((↑(n+1 : ℕ) : K)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      have e := hc n
      have f := hn n
      rw [gaussOpCoeff, hypCoeff]
      field_simp
      ring
    · intro n
      induction n with
      | zero => simp [hypCoeff, OMA.S_mo_280794.pochhammer]
      | succ n ih =>
        rw [hypCoeff, OMA.S_mo_280794.pochhammer, OMA.S_mo_280794.pochhammer,
          OMA.S_mo_280794.pochhammer, Nat.factorial_succ, Nat.cast_mul]
        have e := hc n
        have f := hn n
        field_simp
        linear_combination (a + n) * (b + n) * ih
    · intro v h n
      induction n with
      | zero => simp [hypCoeff]
      | succ n ih =>
        have e := h n
        unfold gaussOpCoeff at e
        rw [hypCoeff, ← mul_div_assoc, eq_div_iff (mul_ne_zero (hc n) (hn n)), ← mul_assoc (v 0), ← ih]
        linear_combination e
    · rintro x y z _ u v rfl rfl rfl
      refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro K _ a b c d e f z _ _
    unfold riemannP riemannQ
    rw [show 1-z-1 = -z by ring, show 1-z = -(z-1) by ring]
    simp only [div_neg, neg_sq, neg_mul_neg, neg_add, neg_neg]
    constructor <;> ring
