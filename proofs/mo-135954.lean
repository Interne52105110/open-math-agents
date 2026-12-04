import OMAStatements.S_mo_135954
import Mathlib

/-!
Take `F t y = 2 t`. The function `y t = t ^ 2` solves the differential equation, but
`y 1 - y 0 = 1 ≠ 0 = F 0 (y 0)`. The sequence `u n = n ^ 2 - n` solves the difference equation;
a continuous solution `y` has `y t - t ^ 2` constant, so `y 1 = y 0 + 1`, which is incompatible
with `u 0 = u 1 = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_135954.main := by
  refine ⟨fun t _ => 2 * t, ⟨fun t => t ^ 2, ?_, ?_⟩, ⟨fun n => (n : ℝ) ^ 2 - n, ?_, ?_⟩⟩
  · intro t
    exact (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
  · intro h
    have h0 := h 0
    norm_num at h0
  · intro n
    show ((n + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ) - ((n : ℝ) ^ 2 - (n : ℝ)) = 2 * (n : ℝ)
    push_cast
    ring
  · rintro ⟨y, hy, hyu⟩
    have hd' : ∀ t, HasDerivAt (fun t => y t - t ^ 2) 0 t := by
      intro t
      have h2 := (hy t).sub (hasDerivAt_pow 2 t)
      exact h2.congr_deriv (by norm_num)
    have hc : y 1 - 1 = y 0 := by
      have h3 := is_const_of_deriv_eq_zero (fun t => (hd' t).differentiableAt)
        (fun t => (hd' t).deriv) 1 0
      simpa using h3
    have h1 : y 1 = 0 := by
      have h3 := hyu 1
      simpa using h3
    have h0 : y 0 = 0 := by
      have h3 := hyu 0
      simpa using h3
    linarith
