import OMAStatements.S_mo_339800
import Mathlib

/-!
If a binary form vanishing at the d distinct points [1 : a i] were c (l s + m t)^d, then
l + m a i = 0 for two distinct a i, forcing l = m = 0. An invertible substitution reduces to
this case. A singular substitution factors through one linear form w, and the product of the
factors (Q - a i P) w gives a constant times w^d.
-/

open OMA.S_mo_339800 in
theorem OMA.solution : type_of% @OMA.S_mo_339800.main := by
  intro d hd a ha
  have hz : ∀ c l m : ℂ, c ≠ 0 → (∀ i, c * (l * 1 + m * a i)^d = 0) → l = 0 ∧ m = 0 := by
    intro c l m hc h
    have e : ∀ i, l + m * a i = 0 := by
      intro i
      have := h i
      rw [mul_one] at this
      exact (pow_eq_zero_iff (by omega)).mp ((mul_eq_zero.mp this).resolve_left hc)
    have hne : a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≠ 0 := by
      intro h0
      have := ha (sub_eq_zero.mp h0)
      exact absurd (congrArg Fin.val this) (by simp)
    have hm : m = 0 := by
      have h2 : m * (a ⟨0, by omega⟩ - a ⟨1, by omega⟩) = 0 := by
        linear_combination e ⟨0, by omega⟩ - e ⟨1, by omega⟩
      exact (mul_eq_zero.mp h2).resolve_right hne
    exact ⟨by linear_combination e ⟨0, by omega⟩ - a ⟨0, by omega⟩ * hm, hm⟩
  have hid : ∀ P Q w : ℂ, form a (P*w) (Q*w) = (∏ i, (Q - a i * P)) * w^d := by
    intro P Q w
    have h1 : ∀ i, Q*w - a i * (P*w) = (Q - a i * P) * w := fun i => by ring
    simp only [form, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · intro A B C D hex
    constructor
    · rintro ⟨c, l, m, hc, hlm, h⟩
      by_contra hΔ
      have e1 : ∀ X Y : ℂ, A * ((D*X - B*Y)/(A*D-B*C)) + B * ((A*Y - C*X)/(A*D-B*C)) = X :=
        fun X Y => by linear_combination X * mul_inv_cancel₀ hΔ
      have e2 : ∀ X Y : ℂ, C * ((D*X - B*Y)/(A*D-B*C)) + D * ((A*Y - C*X)/(A*D-B*C)) = Y :=
        fun X Y => by linear_combination Y * mul_inv_cancel₀ hΔ
      obtain ⟨hl', hm'⟩ := hz c ((l*D - m*C)/(A*D-B*C)) ((m*A - l*B)/(A*D-B*C)) hc (fun i => by
        have hst := h ((D*1 - B*a i)/(A*D-B*C)) ((A*a i - C*1)/(A*D-B*C))
        simp only [e1 1 (a i), e2 1 (a i)] at hst
        rw [show (l*D - m*C)/(A*D-B*C) * 1 + (m*A - l*B)/(A*D-B*C) * a i =
          l*((D*1 - B*a i)/(A*D-B*C)) + m*((A*a i - C*1)/(A*D-B*C)) by ring, ← hst]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by ring))
      have h1 := (div_eq_zero_iff.mp hl').resolve_right hΔ
      have h2 := (div_eq_zero_iff.mp hm').resolve_right hΔ
      have hl : l * (A*D-B*C) = 0 := by linear_combination A * h1 + C * h2
      have hm : m * (A*D-B*C) = 0 := by linear_combination B * h1 + D * h2
      rcases hlm with h3 | h3
      · exact h3 ((mul_eq_zero.mp hl).resolve_right hΔ)
      · exact h3 ((mul_eq_zero.mp hm).resolve_right hΔ)
    · intro hdet
      obtain ⟨P, Q, l, m, hA, hB, hC, hD⟩ :
          ∃ P Q l m : ℂ, A = P*l ∧ B = P*m ∧ C = Q*l ∧ D = Q*m := by
        by_cases hA : A = 0
        · by_cases hC : C = 0
          · exact ⟨B, D, 0, 1, by simp [hA], by ring, by simp [hC], by ring⟩
          · have hBC : B * C = 0 := by linear_combination D * hA - hdet
            have hB0 : B = 0 := (mul_eq_zero.mp hBC).resolve_right hC
            exact ⟨0, C, 1, D/C, by simp [hA], by simp [hB0], by ring,
              by linear_combination (-D) * mul_inv_cancel₀ hC⟩
        · exact ⟨A, C, 1, B/A, by ring, by linear_combination (-B) * mul_inv_cancel₀ hA, by ring,
            by linear_combination A⁻¹ * hdet + (-D) * mul_inv_cancel₀ hA⟩
      have hform : ∀ s t : ℂ, form a (A*s+B*t) (C*s+D*t) = (∏ i, (Q - a i * P)) * (l*s+m*t)^d := by
        intro s t
        rw [show A*s+B*t = P*(l*s+m*t) by rw [hA, hB]; ring,
          show C*s+D*t = Q*(l*s+m*t) by rw [hC, hD]; ring, hid]
      obtain ⟨s0, t0, hne⟩ := hex
      rw [hform] at hne
      refine ⟨∏ i, (Q - a i * P), l, m, left_ne_zero_of_mul hne, ?_, hform⟩
      by_contra hlm
      apply hne
      have hl : l = 0 := by
        by_contra h
        exact hlm (Or.inl h)
      have hm : m = 0 := by
        by_contra h
        exact hlm (Or.inr h)
      rw [hl, hm, zero_mul, zero_mul, add_zero, zero_pow (by omega), mul_zero]
  · intro s t
    simp [form]
  · rintro ⟨c, l, m, hc, hlm, h⟩
    obtain ⟨hl, hm⟩ := hz c l m hc (fun i => by
      rw [← h 1 (a i)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by ring))
    rcases hlm with h1 | h1
    · exact h1 hl
    · exact h1 hm
