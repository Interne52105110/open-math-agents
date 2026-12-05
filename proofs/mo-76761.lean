import OMAStatements.S_mo_76761
import Mathlib

/-!
Each step adds at most one entry to the output, so after `t` steps the trace has length at
most `t`; hence `n ≤ steps n`. A bound `steps n ≤ C * n / log (log n)` then forces
`log (log n) ≤ C` for all large `n`, which fails since `log (log n) → ∞`.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_76761.main := by
  rintro ⟨steps, trace, h0, h1, h2, C, hC, hev⟩
  have hlen : ∀ n t, (trace n t).length ≤ t := by
    intro n t
    induction t with
    | zero => simp [h0]
    | succ t ih => exact (h1 n t).trans (Nat.add_le_add_right ih 1)
  have hsteps : ∀ n, n ≤ steps n := by
    intro n
    have := hlen n (steps n)
    rw [(h2 n).1] at this
    exact this
  have hT : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn1, hn2, hn3⟩ :=
    (hev.and ((hT.eventually_gt_atTop C).and (eventually_ge_atTop 1))).exists
  have hn2' : C < Real.log (Real.log n) := hn2
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn3
  have hL : 0 < Real.log (Real.log n) := hC.trans hn2'
  have hns : (n : ℝ) ≤ steps n := by exact_mod_cast hsteps n
  have key : (n : ℝ) ≤ C * ((n : ℝ) / Real.log (Real.log n)) := hns.trans hn1
  rw [mul_div_assoc', le_div_iff₀ hL] at key
  nlinarith [mul_lt_mul_of_pos_left hn2' hnpos]
