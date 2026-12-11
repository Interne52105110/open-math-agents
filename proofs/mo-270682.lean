import OMAStatements.S_mo_270682
import Mathlib

/-!
A family tending to zero along the cofinite filter is bounded, say by `M`. The integers
`coeffZ i n` have norm at most one in an ultrametric field, so every finite partial sum of the
`n`-th series has norm at most `M * ‖b‖ ^ (2 n)`, hence so does its sum `b ^ n`. This gives
`‖b‖ ^ n ≤ M * ‖b‖ ^ (2 n)`, i.e. `1 ≤ M * ‖b‖ ^ n`, which fails for large `n` since `‖b‖ < 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  intro K _ _ _ _ b hb0 hb1 ⟨a, ha, hsum⟩
  obtain ⟨M, hM⟩ := ha.norm.bddAbove_range_of_cofinite
  have hM' : ∀ i, ‖a i‖ ≤ M := fun i => hM ⟨i, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have key : ∀ n : ℕ, ‖b‖ ^ n ≤ M * (‖b‖ ^ 2) ^ n := by
    intro n
    have h1 := le_of_tendsto (Filter.Tendsto.norm (hsum n)) (b := M * (‖b‖ ^ 2) ^ n)
      (Filter.Eventually.of_forall (fun s =>
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := s) (by positivity)
          (fun i _ => by
            rw [norm_mul, norm_mul, norm_pow, norm_pow]
            have h0 := IsUltrametricDist.norm_intCast_le_one K (OMA.S_mo_270682.coeffZ i n)
            calc ‖a i‖ * ‖((OMA.S_mo_270682.coeffZ i n : ℤ) : K)‖ * (‖b‖ ^ 2) ^ n
                ≤ M * 1 * (‖b‖ ^ 2) ^ n :=
                  mul_le_mul_of_nonneg_right (mul_le_mul (hM' i) h0 (norm_nonneg _) hM0)
                    (by positivity)
              _ = M * (‖b‖ ^ 2) ^ n := by ring)))
    rwa [norm_pow] at h1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (M + 1) by positivity) hb1
  have hp : 0 < ‖b‖ ^ n := pow_pos hbpos n
  have h2 : M * ‖b‖ ^ n < 1 := by
    have h4 : ‖b‖ ^ n * (M + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hn
    nlinarith
  have h3 := key n
  have h5 : (‖b‖ ^ 2) ^ n = ‖b‖ ^ n * ‖b‖ ^ n := by ring
  rw [h5] at h3
  nlinarith [mul_lt_mul_of_pos_right h2 hp]
