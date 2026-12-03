import OMAStatements.S_arxiv_2105_02686
import Mathlib

/-!
Write n = m + 1 and use the recurrence at m and m + 1. Eliminating ν gives x₀ * D = f (m+1) * f m,
so D is nonzero; both claimed identities then follow by clearing the denominator D and taking
linear combinations of the two recurrence instances.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_02686.main := by
  intro f x₀ ν hx hR n hn hfn hfn1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change f m ≠ 0 at hfn1
  show x₀ = f (m + 1) * f m / ((((m + 1 : ℕ) : ℝ) + 1) * f (m + 1 + 1) * f m
      - ((m + 1 : ℕ) : ℝ) * (f (m + 1))^2) ∧
    ν = (((((m + 1 : ℕ) : ℝ)^2 - 1) * f (m + 1 + 1) * f m) - ((m + 1 : ℕ) : ℝ)^2 * (f (m + 1))^2)
      / ((((m + 1 : ℕ) : ℝ) + 1) * f (m + 1 + 1) * f m - ((m + 1 : ℕ) : ℝ) * (f (m + 1))^2)
  have h0 := hR m
  have h1 := hR (m + 1)
  push_cast at h1 ⊢
  have hD : ((m : ℝ) + 1 + 1) * f (m + 1 + 1) * f m - ((m : ℝ) + 1) * (f (m + 1))^2 ≠ 0 := by
    intro h
    apply mul_ne_zero hfn hfn1
    linear_combination x₀ * h - f m * h1 + f (m + 1) * h0
  constructor
  · rw [eq_div_iff hD]
    linear_combination f m * h1 - f (m + 1) * h0
  · rw [eq_div_iff hD]
    linear_combination ((m : ℝ) + 1 + 1) * f (m + 1 + 1) * h0 - ((m : ℝ) + 1) * f (m + 1) * h1
