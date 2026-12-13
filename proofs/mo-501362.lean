import OMAStatements.S_mo_501362
import Mathlib

/-!
All identities hold termwise, so no summability assumption is needed.
Testing the constant one sequence determines each positive square root.
-/

theorem OMA.solution : type_of% @OMA.S_mo_501362.main := by
  intro lam hl L S
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    funext k
    simp [S, L, ← mul_assoc, Real.mul_self_sqrt (hl k)]
  · intro u v
    apply tsum_congr
    intro k
    dsimp [S]
    ring
  · intro u
    apply tsum_nonneg
    intro k
    dsimp [S]
    rw [mul_assoc]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  · intro u
    apply tsum_congr
    intro k
    dsimp [S, L]
    rw [mul_pow, Real.sq_sqrt (hl k), sq, mul_assoc]
  · intro μ hm he k
    have e : μ k ^ 2 = lam k := by
      simpa [L, sq] using congrFun (he (fun _ => 1)) k
    rw [← e, Real.sqrt_sq (hm k)]
