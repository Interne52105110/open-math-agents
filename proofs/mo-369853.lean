import OMAStatements.S_mo_369853
import Mathlib

/-!
Each term is at most 2 M: the first sum has x / p terms of norm at most M and p * (x / p) ≤ x,
the second has x terms. There are π(Q) terms, which gives the first bound. The second follows
from the explicit Chebyshev bound π(Q) ≤ log 4 * Q / log √Q + √Q.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369853.main := by
  intro a M hM ha x Q hx hQ err
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hsum : ∀ (n : ℕ) (f : ℕ → ℂ), (∀ k, ‖f k‖ ≤ M) →
      ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ n * M := by
    intro n f hf
    calc ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖f k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 n, M := Finset.sum_le_sum fun k _ => hf k
      _ = n * M := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hterm : ∀ p ∈ Q.primesLE, ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k) -
      (1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖ ≤ 2 * M := by
    intro p _
    have h1 := hsum (x / p) (fun k => a (p * k)) (fun k => ha _)
    have h2 := hsum x a ha
    have hpx : (p : ℝ) * ((x / p : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.mul_div_le x p
    calc _ ≤ ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k)‖ +
          ‖(1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖ := norm_sub_le _ _
      _ = (p / x) * ‖∑ k ∈ Finset.Icc 1 (x / p), a (p * k)‖ +
          (1 / x) * ‖∑ k ∈ Finset.Icc 1 x, a k‖ := by
        simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      _ ≤ (p / x) * (((x / p : ℕ) : ℝ) * M) + (1 / x) * (x * M) := by gcongr
      _ ≤ 2 * M := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hx']
        nlinarith [mul_le_mul_of_nonneg_right hpx hM]
  have hQ' : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hsumle := Finset.sum_le_card_nsmul Q.primesLE _ (2 * M) hterm
  rw [nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting] at hsumle
  have hfirst : err ≤ 2 * M * ((Nat.primeCounting Q : ℝ) / Q) :=
    calc err ≤ ((Nat.primeCounting Q : ℝ) * (2 * M)) / Q :=
          (div_le_div_iff_of_pos_right hQ0).mpr hsumle
      _ = 2 * M * ((Nat.primeCounting Q : ℝ) / Q) := by ring
  refine ⟨hfirst, hfirst.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have hpi := Chebyshev.pi_le_log4_mul_div hQ'
  rw [Nat.floor_natCast] at hpi
  rw [div_le_iff₀ hQ0, add_mul, div_mul_cancel₀ _ hQ0.ne', div_mul_eq_mul_div]
  exact hpi
