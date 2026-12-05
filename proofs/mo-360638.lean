import OMAStatements.S_mo_360638
import Mathlib

/-!
One step satisfies |step a z| <= a |z|, so by induction |orbit n| <= a^n |x|.
Since a^n |x| tends to 0, the orbit tends to 0 by squeezing.
-/

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha1
  have hstep : ∀ z, |OMA.S_mo_360638.step a z| ≤ a * |z| := by
    intro z
    unfold OMA.S_mo_360638.step
    split_ifs
    · rw [abs_zero]
      exact mul_nonneg ha.le (abs_nonneg z)
    · rw [abs_mul, abs_of_pos ha]
  have hb : ∀ n, |OMA.S_mo_360638.orbit a x n| ≤ a ^ n * |x| := by
    intro n
    induction n with
    | zero =>
      show |x| ≤ a ^ 0 * |x|
      simp
    | succ n ih =>
      show |OMA.S_mo_360638.step a (OMA.S_mo_360638.orbit a x n)| ≤ a ^ (n + 1) * |x|
      calc |OMA.S_mo_360638.step a (OMA.S_mo_360638.orbit a x n)|
          ≤ a * |OMA.S_mo_360638.orbit a x n| := hstep _
        _ ≤ a * (a ^ n * |x|) := mul_le_mul_of_nonneg_left ih ha.le
        _ = a ^ (n + 1) * |x| := by ring
  refine ⟨hb, ?_⟩
  have ht : Filter.Tendsto (fun n : ℕ => a ^ n * |x|) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).mul_const |x|
    rw [zero_mul] at h0
    exact h0
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb n) ht
