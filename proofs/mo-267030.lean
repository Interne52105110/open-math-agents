import OMAStatements.S_mo_267030
import Mathlib

/-!
`count m t = m * ⌊t / m⌋`. Take `m = ⌈|C|⌉ + 2`, so `m - 1 > C`. Given `T`, let `k = ⌈|T|⌉` and
`t = m * k + (m - 1)`, a natural number with `t ≥ k ≥ T`. Then `⌊t / m⌋ = k`, so
`count m t = m * k` and `|count m t - t| = m - 1 > C`.
-/

open OMA.S_mo_267030 in
theorem OMA.solution : type_of% @OMA.S_mo_267030.main := by
  intro C
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈|C|⌉₊ + 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by omega
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have hmC : C < (m : ℝ) - 1 := by
    have h1 : |C| ≤ (⌈|C|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : C ≤ |C| := le_abs_self C
    rw [hm]
    push_cast
    linarith
  refine ⟨m, hm0, fun T => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈|T|⌉₊ := ⟨_, rfl⟩
  have hkT : T ≤ (k : ℝ) := by
    rw [hk]
    exact (le_abs_self T).trans (Nat.le_ceil _)
  have hcount : count m ((m * k + (m - 1) : ℕ) : ℝ) = m * k := by
    unfold OMA.S_mo_267030.count
    rw [Nat.floor_div_eq_div, Nat.mul_add_div hm0, Nat.div_eq_of_lt (by omega), add_zero,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h4 : ((m * k + (m - 1) : ℕ) : ℝ) = (m : ℝ) * k + ((m : ℝ) - 1) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm0, Nat.cast_one]
  refine ⟨((m * k + (m - 1) : ℕ) : ℝ), Nat.cast_nonneg _, ?_, ?_⟩
  · have h3 : (k : ℝ) ≤ ((m * k + (m - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left k hm0))
    linarith
  · have h5 : |((m * k : ℕ) : ℝ) - ((m * k + (m - 1) : ℕ) : ℝ)| = (m : ℝ) - 1 := by
      rw [h4, abs_sub_comm, Nat.cast_mul, abs_of_nonneg (by linarith)]
      ring
    rw [hcount, h5]
    exact hmC
