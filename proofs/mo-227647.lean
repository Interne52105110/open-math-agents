import OMAStatements.S_mo_227647
import Mathlib

/-!
Compare weights off the zero mode and test on the first mode.
For the second bound sum a rescaled square inequality, using the
Basel sum on both halves of the integers. Inverse squares give equality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227647.main := by
  constructor
  · intro s hs
    constructor
    · intro c hc h
      have hle (k : ℤ) : ‖c k‖ ^ 2 ≤ |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2 := by
        by_cases hk : k = 0
        · simp [hk, hc]
        have ha : (1 : ℝ) ≤ |(k : ℝ)| := by
          exact_mod_cast (show (1 : ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
        exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow ha (by positivity))
      have h' := Summable.of_nonneg_of_le (fun k => sq_nonneg ‖c k‖) hle h
      exact ⟨h', h'.tsum_le_tsum hle h⟩
    · refine ⟨fun k => if k = 1 then 1 else 0, by simp, ?_, ?_⟩
      · rw [tsum_eq_single 1 (by intro k hk; simp [hk])]
        simp
      · rw [tsum_eq_single 1 (by intro k hk; simp [hk]),
          tsum_eq_single 1 (by intro k hk; simp [hk])]
        simp
  let b : ℤ → ℝ := fun k => 1 / (k : ℝ) ^ 2
  let B := Real.pi ^ 2 / 3
  have hp : 0 < B := by unfold B; positivity
  have hb : HasSum b B := by
    have h₁ : HasSum (fun n : ℕ => b n) (Real.pi ^ 2 / 6) := by
      simpa [b] using hasSum_zeta_two
    have h₂ : HasSum (fun n : ℕ => b (-n)) (Real.pi ^ 2 / 6) := by
      simpa [b] using hasSum_zeta_two
    have ht := HasSum.of_nat_of_neg (f := b) h₁ h₂
    have he : Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 - b 0 = B := by
      simp [B, b]
      ring
    rw [← he]
    exact ht
  constructor
  · intro c hc h
    let a (k : ℤ) := (k : ℝ) ^ 2 * ‖c k‖ ^ 2
    have bound (u v : ℝ) (k : ℤ) :
        2 * u * v * ‖c k‖ ≤ u ^ 2 * a k + v ^ 2 * b k := by
      by_cases hk : k = 0
      · simp [hk, hc, a, b]
      have hn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      unfold a b
      field_simp
      rw [le_div_iff₀ (sq_pos_of_ne_zero hn)]
      nlinarith [sq_nonneg (u * (k : ℝ) ^ 2 * ‖c k‖ - v)]
    have hc' : Summable (fun k => ‖c k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h.add hb.summable)
      intro k
      change ‖c k‖ ≤ a k + b k
      linarith [bound 1 1 k, norm_nonneg (c k)]
    refine ⟨hc', ?_⟩
    let S := ∑' k, ‖c k‖
    have hh := (hc'.mul_left (2 * B * S)).tsum_le_tsum (bound B S)
      ((h.mul_left (B ^ 2)).add (hb.summable.mul_left (S ^ 2)))
    rw [tsum_mul_left, (h.mul_left (B ^ 2)).tsum_add (hb.summable.mul_left (S ^ 2)),
      tsum_mul_left, tsum_mul_left, hb.tsum_eq] at hh
    apply le_of_mul_le_mul_left _ hp
    change B * S ^ 2 ≤ B * (B * ∑' k, a k)
    change 2 * B * S * S ≤ B ^ 2 * (∑' k, a k) + S ^ 2 * B at hh
    linarith
  · let c : ℤ → ℂ := fun k => (b k : ℂ)
    have hnorm : (fun k => ‖c k‖) = b := by
      funext k
      simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b k by unfold b; positivity)]
    have hw : (fun k : ℤ => (k : ℝ) ^ 2 * ‖c k‖ ^ 2) = b := by
      funext k
      rw [show ‖c k‖ = b k from congrFun hnorm k]
      by_cases hk : k = 0
      · simp [hk, b]
      have hn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      unfold b
      field_simp
    refine ⟨c, by simp [c, b], ?_⟩
    rw [hw, hnorm, hb.tsum_eq]
    exact ⟨hb.summable, hp, pow_two B⟩
