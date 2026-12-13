import OMAStatements.S_mo_452101
import Mathlib

/-!
Factor a geometric lower bound out of the difference of the two norm powers.
The reverse triangle inequality then gives a summable majorant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hne
  have bound (a b : ℝ) (ha : 1 < a) (hab : a < b) :
      Summable (fun i : ℕ => 1 / |a ^ (i + 1) - b ^ (i + 1)|) := by
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hg := (summable_geometric_of_lt_one (inv_nonneg.mpr ha0.le)
      (inv_lt_one_of_one_lt₀ ha)).mul_right (b - a)⁻¹
    refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ hg
    intro i
    rw [inv_pow, ← mul_inv, ← one_div]
    apply one_div_le_one_div_of_le (mul_pos (pow_pos ha0 i) (sub_pos.mpr hab))
    refine le_trans ?_ (neg_le_abs _)
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0.le hab.le i) hb0.le]
  have hs : Summable (fun i : ℕ => 1 / |‖x‖ ^ (i + 1) - ‖y‖ ^ (i + 1)|) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact bound _ _ hx h
    · have eq : (fun i : ℕ => 1 / |‖x‖ ^ (i + 1) - ‖y‖ ^ (i + 1)|) =
          (fun i : ℕ => 1 / |‖y‖ ^ (i + 1) - ‖x‖ ^ (i + 1)|) := by
        funext i
        rw [abs_sub_comm]
      rw [eq]
      exact bound _ _ hy h
  have hn : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ hs
    intro i
    rw [norm_div, norm_one]
    have hp : ‖x‖ ^ (i + 1) ≠ ‖y‖ ^ (i + 1) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (pow_lt_pow_left₀ h (norm_nonneg _) (Nat.succ_ne_zero i)).ne
      · exact (pow_lt_pow_left₀ h (norm_nonneg _) (Nat.succ_ne_zero i)).ne'
    apply one_div_le_one_div_of_le (abs_pos.mpr (sub_ne_zero.mpr hp))
    simpa only [norm_pow] using abs_norm_sub_norm_le (x ^ (i + 1)) (y ^ (i + 1))
  exact ⟨hn.of_norm, hn⟩
