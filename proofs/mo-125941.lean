import OMAStatements.S_mo_125941

/-!
Let `E = (42, 40, 38, 32, 22, 0)` be the expected hitting times of the absorbing state. They solve
`E s = 1 + (E (afterHead s) + E (afterTail s)) / 2` for `s ≠ 5`, and `E s ≤ 42`. By induction
`0 ≤ E s - capped n s ≤ (41/42) ^ n * E s`, because the error at time `n + 1` is the average of
two errors at time `n` and `E s - 1 ≤ (41/42) E s`.
-/

namespace MO125941

open OMA.S_mo_125941

/-- The expected hitting times. -/
def E : Fin 6 → ℝ := ![42, 40, 38, 32, 22, 0]

theorem E_eq (s : Fin 6) (hs : s ≠ 5) : E s - 1 = (E (afterHead s) + E (afterTail s)) / 2 := by
  fin_cases s <;> simp [E, afterHead, afterTail] at hs ⊢ <;> norm_num

theorem E_le (s : Fin 6) : E s ≤ 42 := by
  fin_cases s <;> simp [E] <;> norm_num

theorem E_nonneg (s : Fin 6) : 0 ≤ E s := by
  fin_cases s <;> simp [E]

theorem bound : ∀ (n : ℕ) (s : Fin 6),
    0 ≤ E s - capped n s ∧ E s - capped n s ≤ (41 / 42 : ℝ) ^ n * E s := by
  intro n
  induction n with
  | zero =>
    intro s
    have h := E_nonneg s
    simp only [capped, sub_zero, pow_zero, one_mul]
    exact ⟨h, le_rfl⟩
  | succ n ih =>
    intro s
    by_cases hs : s = 5
    · subst hs
      simp [capped, E]
    · have hc : capped (n + 1) s = 1 + (capped n (afterHead s) + capped n (afterTail s)) / 2 := by
        simp [capped, hs]
      have he := E_eq s hs
      obtain ⟨h1, h2⟩ := ih (afterHead s)
      obtain ⟨h3, h4⟩ := ih (afterTail s)
      have hle := E_le s
      have hpow : (0 : ℝ) ≤ (41 / 42 : ℝ) ^ n := by positivity
      rw [hc]
      constructor
      · linarith
      · have h5 : E s - (1 + (capped n (afterHead s) + capped n (afterTail s)) / 2)
            ≤ (41 / 42 : ℝ) ^ n * (E s - 1) := by
          have h6 : (41 / 42 : ℝ) ^ n * (E s - 1)
              = ((41 / 42 : ℝ) ^ n * E (afterHead s) + (41 / 42 : ℝ) ^ n * E (afterTail s)) / 2 := by
            rw [he]
            ring
          rw [h6]
          linarith
        have h7 : E s - 1 ≤ 41 / 42 * E s := by linarith
        calc E s - (1 + (capped n (afterHead s) + capped n (afterTail s)) / 2)
            ≤ (41 / 42 : ℝ) ^ n * (E s - 1) := h5
          _ ≤ (41 / 42 : ℝ) ^ n * (41 / 42 * E s) := mul_le_mul_of_nonneg_left h7 hpow
          _ = (41 / 42 : ℝ) ^ (n + 1) * E s := by ring

end MO125941

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_125941.main := by
  have h42 : MO125941.E 0 = 42 := by simp [MO125941.E]
  have hlim : Tendsto (fun n : ℕ => (41 / 42 : ℝ) ^ n * 42) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 41 / 42)
      (by norm_num : (41 / 42 : ℝ) < 1)).mul_const (42 : ℝ)
    rwa [zero_mul] at h1
  have hsq : Tendsto (fun n : ℕ => 42 - OMA.S_mo_125941.capped n 0) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
    · intro n
      have h := (MO125941.bound n 0).1
      rw [h42] at h
      exact h
    · intro n
      have h := (MO125941.bound n 0).2
      rw [h42] at h
      exact h
  have h3 := (tendsto_const_nhds (x := (42 : ℝ))).sub hsq
  rw [sub_zero] at h3
  refine h3.congr (fun n => ?_)
  ring
