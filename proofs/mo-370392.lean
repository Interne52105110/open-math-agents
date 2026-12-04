import OMAStatements.S_mo_370392
import Mathlib

/-!
The integral of `x ^ n` over `[-L, L]` is given by `integral_pow`; the closed form of every
moment follows by algebra. The moments 1, 2, 4 are then `0`, `L^2/3`, `L^4/5`, so the connected
four-point correction is `L^4/5 - L^4/3 = -(2/15) L^4`, which is nonzero since `L > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_370392.main := by
  intro L hL
  have key : ∀ n : ℕ, OMA.S_mo_370392.moment L n
      = (1 - (-1 : ℝ)^(n+1)) * L^n / (2*((n:ℝ)+1)) := by
    intro n
    unfold OMA.S_mo_370392.moment
    rw [integral_pow, neg_pow, pow_succ L n]
    have h1 : ((n:ℝ) + 1) * (2 * L) ≠ 0 := by positivity
    have h2 : 2 * ((n:ℝ) + 1) ≠ 0 := by positivity
    rw [div_div, div_eq_div_iff h1 h2]
    ring
  have m2 : OMA.S_mo_370392.moment L 2 = L^2/3 := by
    rw [key]
    push_cast
    ring
  have m4 : OMA.S_mo_370392.moment L 4 = L^4/5 := by
    rw [key]
    push_cast
    ring
  have hc : OMA.S_mo_370392.moment L 4 - 3 * (OMA.S_mo_370392.moment L 2)^2
      = -(2/15)*L^4 := by
    rw [m2, m4]
    ring
  refine ⟨key, ?_, hc, ?_⟩
  · rw [key]
    norm_num
  · intro h
    rw [h, sub_self] at hc
    linarith [pow_pos hL 4]
