import OMAStatements.S_mo_261601
import Mathlib

/-!
Direct computation: with d = star τ - τ the combination of wedges is (d,0,-d,d,0,d),
so after scaling by d⁻¹ (d ≠ 0 since τ.im > 0) the pairing with η is
η 0 + η 2 - η 3 + η 5.
-/

open OMA.S_mo_261601 in
theorem OMA.solution : type_of% @OMA.S_mo_261601.main := by
  intro τ hτ a b A B η
  have hd : (starRingEnd ℂ) τ - τ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact absurd (Complex.conj_eq_iff_im.mp h) hτ.ne'
  simp only [pair, diagIntegral, wedge, a, b, A, B, z₁, z₂]
  simp
  linear_combination (η 5 - η 3 + η 2 + η 0) * mul_inv_cancel₀ hd
