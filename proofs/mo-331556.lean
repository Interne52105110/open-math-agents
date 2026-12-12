import OMAStatements.S_mo_331556
import Mathlib

/-!
Differentiate the operator exponential and evaluate at a constant vector. Commuting scalar multiples have commuting exponentials.
-/

open NormedSpace in
theorem OMA.solution : type_of% @OMA.S_mo_331556.main := by
  intro E _ _ _ A B h
  refine ⟨by simp, ?_, ?_⟩
  · intro t x
    have hd := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
    rw [map_zero, add_zero] at hd
    exact hd
  · intro s t x
    have hc : Commute (t • A) (s • B) := by
      change (t • A) * (s • B) = (s • B) * (t • A)
      rw [smul_mul_assoc, mul_smul_comm, h, ← smul_mul_assoc, ← mul_smul_comm]
    exact DFunLike.congr_fun hc.exp.eq x
