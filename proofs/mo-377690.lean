import OMAStatements.S_mo_377690
import Mathlib

/-!
Compare the weighted series termwise with the Parseval series scaled by the first weight. Orthonormality leaves a single term for the first eigenvector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_377690.main := by
  intro H _ _ _ b lam _ h
  constructor
  · intro f hf hs
    have hp : HasSum (fun k => (inner ℝ (b k) f) ^ 2) (‖f‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq, real_inner_comm _ f, sq] using
        b.hasSum_inner_mul_inner f f
    apply hasSum_le _ (hp.mul_left (lam 1)) hs.hasSum
    intro k
    cases k with
    | zero => simp [hf]
    | succ k => exact mul_le_mul_of_nonneg_right (h _ (Nat.succ_pos k)) (sq_nonneg _)
  · rw [tsum_eq_single 1]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1]
      simp
    · intro k hk
      simp [b.orthonormal.2 hk]
