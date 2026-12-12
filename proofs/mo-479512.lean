import OMAStatements.S_mo_479512
import Mathlib

/-!
Only the `j`-th coordinate differs between the two sums; there the difference is
`|b + 1| - |b - 1| = 2 b` for `b ∈ [-1, 1]`, and `sign (2 b) = sign b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_479512.main := by
  intro ι _ _ bdy j h1 h2 τ
  have key : OMA.S_mo_479512.massNorm (bdy + τ) - OMA.S_mo_479512.massNorm (bdy - τ)
      = 2 * bdy j := by
    unfold OMA.S_mo_479512.massNorm
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · have hτj : τ j = 1 := Pi.single_eq_same j 1
      rw [Pi.add_apply, Pi.sub_apply, hτj, abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]
      ring
    · intro i _ hi
      have hτi : τ i = 0 := Pi.single_eq_of_ne hi 1
      rw [Pi.add_apply, Pi.sub_apply, hτi, add_zero, sub_zero, sub_self]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨key, ?_⟩
  rw [key]
  rcases lt_trichotomy (bdy j) 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (by linarith)]
  · rw [h, mul_zero]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (by linarith)]
