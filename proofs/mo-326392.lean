import OMAStatements.S_mo_326392
import Mathlib

/-!
If q ≠ 0, some coefficient c = ⟪b i, q⟫ is nonzero. By symmetry, ⟪b i, T^n q⟫ = conj (eig i)^n * c,
so ‖eig i‖^n ‖c‖ ≤ ‖T^n q‖. If ‖T^n q‖^(1/n) → 0, then eventually ‖T^n q‖ < (‖eig i‖/2)^n,
giving ‖c‖ < (1/2)^n for large n, a contradiction.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_326392.main := by
  intro 𝕜 E ι _ _ _ T b eig hsym hT heig q hq
  by_contra hq0
  obtain ⟨i, hi⟩ : ∃ i, inner 𝕜 (b i) q ≠ 0 := by
    by_contra hall
    rw [not_exists] at hall
    have hall' : ∀ i, inner 𝕜 (b i) q = 0 := fun i => not_not.mp (hall i)
    apply hq0
    have hs := b.hasSum_repr q
    simp only [b.repr_apply_apply, hall', zero_smul] at hs
    exact hs.unique hasSum_zero
  have hpow : ∀ n : ℕ, (T ^ n) (b i) = eig i ^ n • b i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hT, smul_smul, pow_succ]
  have hsymn : ∀ n : ℕ, ∀ x y, inner 𝕜 ((T ^ n) x) y = inner 𝕜 x ((T ^ n) y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x y
      calc inner 𝕜 ((T ^ (n + 1)) x) y = inner 𝕜 (T ((T ^ n) x)) y := by
            rw [pow_succ', mul_apply_eq_comp]
        _ = inner 𝕜 ((T ^ n) x) (T y) := hsym _ _
        _ = inner 𝕜 x ((T ^ n) (T y)) := ih _ _
        _ = inner 𝕜 x ((T ^ (n + 1)) y) := by rw [pow_succ, mul_apply_eq_comp]
  have hbound : ∀ n : ℕ, ‖eig i‖ ^ n * ‖inner 𝕜 (b i) q‖ ≤ ‖(T ^ n) q‖ := by
    intro n
    have h1 : inner 𝕜 (b i) ((T ^ n) q) = (starRingEnd 𝕜) (eig i ^ n) * inner 𝕜 (b i) q := by
      rw [← hsymn, hpow, inner_smul_left]
    calc ‖eig i‖ ^ n * ‖inner 𝕜 (b i) q‖ = ‖inner 𝕜 (b i) ((T ^ n) q)‖ := by
          rw [h1, norm_mul, RCLike.norm_conj, norm_pow]
      _ ≤ ‖b i‖ * ‖(T ^ n) q‖ := norm_inner_le_norm _ _
      _ = ‖(T ^ n) q‖ := by rw [b.orthonormal.1 i, one_mul]
  have ha : 0 < ‖eig i‖ := norm_pos_iff.mpr (heig i)
  have hd : 0 < ‖inner 𝕜 (b i) q‖ := norm_pos_iff.mpr hi
  have hev1 : ∀ᶠ n : ℕ in atTop, ‖(T ^ n) q‖ ^ (1 / (n : ℝ)) < ‖eig i‖ / 2 :=
    (tendsto_order.1 hq).2 _ (by positivity)
  have hev2 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < ‖inner 𝕜 (b i) q‖ :=
    (tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).2 _ hd
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev1.and (hev2.and (eventually_ge_atTop 1))).exists
  have hn0 : n ≠ 0 := by omega
  have key : ‖(T ^ n) q‖ < (‖eig i‖ / 2) ^ n := by
    have e : ‖(T ^ n) q‖ = (‖(T ^ n) q‖ ^ (1 / (n : ℝ))) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div,
        inv_mul_cancel₀ (by exact_mod_cast hn0), Real.rpow_one]
    rw [e]
    exact pow_lt_pow_left₀ hn1 (Real.rpow_nonneg (norm_nonneg _) _) hn0
  have hsplit : (‖eig i‖ / 2) ^ n = ‖eig i‖ ^ n * (1 / 2) ^ n := by
    rw [div_eq_mul_one_div (‖eig i‖) 2, mul_pow]
  have m := mul_lt_mul_of_pos_left hn2 (pow_pos ha n)
  linarith [hbound n]
