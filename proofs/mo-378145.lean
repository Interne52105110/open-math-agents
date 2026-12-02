import OMAStatements.S_mo_378145
import Mathlib

/-!
Convexity at the midpoint of `(1, 1)` and `(1, 3)` would give
`log 3 ≤ (log 2 + log 4) / 2 = (3 / 2) log 2`, i.e. `log 9 ≤ log 8`, which is false.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378145.main := by
  intro h
  have hp : ((1 : ℝ), (1 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    Set.mk_mem_prod (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr one_pos)
  have hq : ((1 : ℝ), (3 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    Set.mk_mem_prod (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by norm_num))
  have h2 : (1 / 2 * 1 + 1 / 2 * 1 : ℝ) * Real.log (1 + (1 / 2 * 1 + 1 / 2 * 3)) ≤
      1 / 2 * (1 * Real.log (1 + 1)) + 1 / 2 * (1 * Real.log (1 + 3)) :=
    h.2 hp hq (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have e3 : (1 : ℝ) + (1 / 2 * 1 + 1 / 2 * 3) = 3 := by norm_num
  have e2 : (1 : ℝ) + 1 = 2 := by norm_num
  have e4 : (1 : ℝ) + 3 = 4 := by norm_num
  rw [e3, e2, e4] at h2
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
  have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [h4, Real.log_pow, Nat.cast_ofNat]
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [h8, Real.log_pow, Nat.cast_ofNat]
  have l9 : Real.log 9 = 2 * Real.log 3 := by
    rw [h9, Real.log_pow, Nat.cast_ofNat]
  have hlt : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith
