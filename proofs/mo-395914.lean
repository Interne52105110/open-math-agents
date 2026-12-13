import OMAStatements.S_mo_395914
import Mathlib

/-!
The coupled recurrences preserve the Pell identity. The real roots of U
already account for its full degree, so mapping to the complex numbers
gives all critical points. Evaluate T there by the cosine formula.
-/

open Polynomial Polynomial.Chebyshev in
theorem OMA.solution : type_of% @OMA.S_mo_395914.main := by
  intro n hn
  have pell (m : ℕ) : (T ℂ (m + 1)) ^ 2 - 1 = (X ^ 2 - 1) * (U ℂ m) ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, show (m : ℤ) + 1 + 1 = m + 2 by ring,
        T_eq_X_mul_T_sub_pol_U, U_eq_X_mul_U_add_T]
      linear_combination ih
  have hp : (T ℂ n) ^ 2 - 1 = (X ^ 2 - 1) * (U ℂ ((n : ℤ) - 1)) ^ 2 := by
    simpa only [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] using pell (n - 1)
  have hd (z : ℂ) : (T ℂ n).derivative.eval z = 0 ↔
      (U ℂ ((n : ℤ) - 1)).eval z = 0 := by
    rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast,
      mul_eq_zero_iff_left (Nat.cast_ne_zero.mpr (by omega : n ≠ 0) : (n : ℂ) ≠ 0)]
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro z hz
    have h := congrArg (eval z) hp
    rw [eval_sub, eval_pow, eval_one, eval_mul, eval_pow, (hd z).mp hz,
      zero_pow two_ne_zero, mul_zero, sub_eq_zero] at h
    exact sq_eq_one_iff.mp h
  · intro z
    rw [hd]
    obtain _ | m := n
    · omega
    rw [Nat.cast_succ, add_sub_cancel_right]
    have hc : (U ℝ m).roots.card = (U ℝ m).natDegree := by
      rw [roots_U_real, ← Finset.card_def, Finset.card_image_of_injOn,
        Finset.card_range, natDegree_U_natCast]
      exact (Finset.range m).nodup_map_iff_injOn.mp (roots_U_real_nodup m)
    have hr := roots_map_of_injective_of_card_eq_natDegree Complex.ofRealHom.injective hc
    rw [map_U, roots_U_real] at hr
    rw [← IsRoot.def, ← mem_roots (U_ne_zero ℂ _ (by omega)), ← hr]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i + 1, by omega, by omega, by simp⟩
    · rintro ⟨k, hk, hkm, rfl⟩
      obtain _ | i := k
      · omega
      exact ⟨_, ⟨i, by omega, rfl⟩, by simp⟩
  · intro k _ _
    rw [← complex_ofReal_eval_T, T_real_cos, Int.cast_natCast,
      mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Real.cos_nat_mul_pi]
    simp
