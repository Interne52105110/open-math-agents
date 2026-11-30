import OMAStatements.S_mo_444617

/-!
Take `f = X²` and `g = X + X²`, so that `f ∘ g = X² + 2 X³ + X⁴`.

* For `w = re`: the height of `g` at `0` is `1`, the height of `f` at `1` is `1 + 2 = 3`, and
  the height of `f ∘ g` at `0` is `2`.
* For `w = log ‖·‖`: the height of `g` at `0` is `0`, the height of `f` at `0` is `0`, and the
  height of `f ∘ g` at `0` is `log 2 ≠ 0`.
-/

open OMA.S_mo_444617 Polynomial

namespace MO444617

theorem height_of (w : ℂ → ℝ) (p : ℂ[X]) (x y : ℝ) (n₀ : ℕ) (h0 : p.coeff n₀ ≠ 0)
    (hy : y = w (p.coeff n₀) + n₀ * x)
    (hle : ∀ n, p.coeff n ≠ 0 → w (p.coeff n) + n * x ≤ y) : Height w p x y := by
  refine ⟨⟨n₀, h0, hy⟩, ?_⟩
  rintro a ⟨n, hn, rfl⟩
  exact hle n hn

theorem f_coeff_ne {n : ℕ} (h : (X ^ 2 : ℂ[X]).coeff n ≠ 0) : n = 2 := by
  rw [coeff_X_pow] at h
  by_contra hn
  exact h (if_neg hn)

theorem f_coeff_two : (X ^ 2 : ℂ[X]).coeff 2 = 1 := by
  rw [coeff_X_pow, if_pos rfl]

theorem g_coeff_ne {n : ℕ} (h : (X + X ^ 2 : ℂ[X]).coeff n ≠ 0) : n = 1 ∨ n = 2 := by
  by_contra hn
  have hn1 : ¬ n = 1 := fun e => hn (Or.inl e)
  have hn2 : ¬ n = 2 := fun e => hn (Or.inr e)
  apply h
  rw [coeff_add, coeff_X, coeff_X_pow, if_neg (Ne.symm hn1), if_neg hn2, add_zero]

theorem g_coeff_one : (X + X ^ 2 : ℂ[X]).coeff 1 = 1 := by
  rw [coeff_add, coeff_X, coeff_X_pow, if_pos rfl, if_neg (by norm_num), add_zero]

theorem g_coeff_two : (X + X ^ 2 : ℂ[X]).coeff 2 = 1 := by
  rw [coeff_add, coeff_X, coeff_X_pow, if_neg (by norm_num), if_pos rfl, zero_add]

theorem comp_eq : (X ^ 2 : ℂ[X]).comp (X + X ^ 2) = X ^ 2 + C 2 * X ^ 3 + X ^ 4 := by
  rw [X_pow_comp, show (C 2 : ℂ[X]) = 2 from map_ofNat C 2]
  ring

theorem h_coeff (n : ℕ) : (X ^ 2 + C 2 * X ^ 3 + X ^ 4 : ℂ[X]).coeff n
    = ((if n = 2 then 1 else 0) + (if n = 3 then 2 else 0)) + (if n = 4 then 1 else 0) := by
  rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_X_pow]

theorem h_coeff_ne {n : ℕ} (h : (X ^ 2 + C 2 * X ^ 3 + X ^ 4 : ℂ[X]).coeff n ≠ 0) :
    n = 2 ∨ n = 3 ∨ n = 4 := by
  by_contra hn
  have hn2 : ¬ n = 2 := fun e => hn (Or.inl e)
  have hn3 : ¬ n = 3 := fun e => hn (Or.inr (Or.inl e))
  have hn4 : ¬ n = 4 := fun e => hn (Or.inr (Or.inr e))
  apply h
  rw [h_coeff, if_neg hn2, if_neg hn3, if_neg hn4, add_zero, add_zero]

theorem h_coeff_two : (X ^ 2 + C 2 * X ^ 3 + X ^ 4 : ℂ[X]).coeff 2 = 1 := by
  rw [h_coeff, if_pos rfl, if_neg (by norm_num), if_neg (by norm_num), add_zero, add_zero]

theorem h_coeff_three : (X ^ 2 + C 2 * X ^ 3 + X ^ 4 : ℂ[X]).coeff 3 = 2 := by
  rw [h_coeff, if_neg (by norm_num), if_pos rfl, if_neg (by norm_num), zero_add, add_zero]

theorem h_coeff_four : (X ^ 2 + C 2 * X ^ 3 + X ^ 4 : ℂ[X]).coeff 4 = 1 := by
  rw [h_coeff, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl, add_zero, zero_add]

theorem fail_re : Failure Complex.re (X ^ 2) (X + X ^ 2) := by
  refine ⟨1, 3, 2, ?_, ?_, ?_, by norm_num⟩
  · refine height_of _ _ _ _ 1 (by rw [g_coeff_one]; exact one_ne_zero)
      (by rw [g_coeff_one]; simp) ?_
    intro n hn
    rcases g_coeff_ne hn with rfl | rfl
    · rw [g_coeff_one]
      simp
    · rw [g_coeff_two]
      simp
  · refine height_of _ _ _ _ 2 (by rw [f_coeff_two]; exact one_ne_zero)
      (by rw [f_coeff_two]; norm_num) ?_
    intro n hn
    obtain rfl := f_coeff_ne hn
    rw [f_coeff_two]
    norm_num
  · rw [comp_eq]
    refine height_of _ _ _ _ 3 (by rw [h_coeff_three]; exact two_ne_zero)
      (by rw [h_coeff_three]; simp) ?_
    intro n hn
    rcases h_coeff_ne hn with rfl | rfl | rfl
    · rw [h_coeff_two]
      norm_num
    · rw [h_coeff_three]
      norm_num
    · rw [h_coeff_four]
      norm_num

theorem fail_log : Failure (fun c => Real.log ‖c‖) (X ^ 2) (X + X ^ 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have n2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  refine ⟨0, 0, Real.log 2, ?_, ?_, ?_, hl.ne⟩
  · refine height_of _ _ _ _ 1 (by rw [g_coeff_one]; exact one_ne_zero)
      (by rw [g_coeff_one]; simp) ?_
    intro n hn
    rcases g_coeff_ne hn with rfl | rfl
    · rw [g_coeff_one]
      simp
    · rw [g_coeff_two]
      simp
  · refine height_of _ _ _ _ 2 (by rw [f_coeff_two]; exact one_ne_zero)
      (by rw [f_coeff_two]; simp) ?_
    intro n hn
    obtain rfl := f_coeff_ne hn
    rw [f_coeff_two]
    simp
  · rw [comp_eq]
    refine height_of _ _ _ _ 3 (by rw [h_coeff_three]; exact two_ne_zero)
      (by rw [h_coeff_three]; simp only [n2, Nat.cast_ofNat, mul_zero, add_zero]) ?_
    intro n hn
    rcases h_coeff_ne hn with rfl | rfl | rfl
    · rw [h_coeff_two]
      simp only [norm_one, Real.log_one, Nat.cast_ofNat, mul_zero, add_zero]
      exact hl.le
    · rw [h_coeff_three]
      simp only [n2, Nat.cast_ofNat, mul_zero, add_zero, le_refl]
    · rw [h_coeff_four]
      simp only [norm_one, Real.log_one, Nat.cast_ofNat, mul_zero, add_zero]
      exact hl.le

end MO444617

open MO444617 in
theorem OMA.solution : type_of% @OMA.S_mo_444617.main := by
  refine ⟨X ^ 2, X + X ^ 2, ?_, ?_, ?_, fail_re, fail_log⟩
  · rw [coeff_X_pow, if_neg (by norm_num)]
  · rw [coeff_add, coeff_X, coeff_X_pow, if_neg (by norm_num), if_neg (by norm_num), add_zero]
  · intro p hp n hn
    rcases hp with rfl | hp
    · obtain rfl := f_coeff_ne hn
      rw [f_coeff_two]
      simp
    · have hp' : p = X + X ^ 2 := hp
      subst hp'
      rcases g_coeff_ne hn with rfl | rfl
      · rw [g_coeff_one]
        simp
      · rw [g_coeff_two]
        simp
