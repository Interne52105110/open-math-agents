import OMAStatements.S_mo_251368
import Mathlib

/-!
Bound the harmonic numbers between log n and 1 + log n.
Below the threshold a convergent power series majorizes the terms.
At and above it the terms dominate a fixed multiple of the harmonic series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  have bounds (n : ℕ) :
      0 ≤ (harmonic (n + 1) : ℝ) ∧
      Real.log (↑(n + 1 : ℕ)) ≤ (harmonic (n + 1) : ℝ) := by
    have h : Real.log (↑(n + 1 : ℕ)) ≤ (harmonic (n + 1) : ℝ) :=
      (Real.log_le_log (by positivity) (show (↑(n + 1 : ℕ) : ℝ) ≤ ↑(n + 1 + 1 : ℕ) by
        exact_mod_cast Nat.le_succ (n + 1))).trans (log_add_one_le_harmonic (n + 1))
    exact ⟨(Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))).trans h, h⟩
  rw [← Real.log_lt_log_iff hz (Real.exp_pos _), Real.log_exp]
  constructor
  · intro hs
    by_contra! h
    have hd : Summable (fun n : ℕ => (↑(n + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hs.mul_left (Real.exp 1))
      intro n
      simp only [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos
        (show (0 : ℝ) < ↑(n + 1 : ℕ) by positivity), ← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right h (bounds n).1, harmonic_le_one_add_log (n + 1)]
    have hh := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-1 : ℝ)) 1).mp hd
    exact (lt_irrefl _) (Real.summable_nat_rpow.mp hh)
  · intro h
    have hs := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ Real.log z) 1).mpr
      (Real.summable_nat_rpow.mpr h)
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hs
    intro n
    simp only [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos
      (show (0 : ℝ) < ↑(n + 1 : ℕ) by positivity), Real.exp_le_exp]
    linarith [mul_le_mul_of_nonpos_left (bounds n).2 (show Real.log z ≤ 0 by linarith)]
