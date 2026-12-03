import OMAStatements.S_mo_164803
import Mathlib

/-!
Disproof. Take A₁ = A₂ = 1 and S t = log t + 1 + t ^ (-1/4) (allowed with C = 1).
With D t = 1 + log x - log t one has log t + 1 = -D t + (log x + 2), so
I S x - claimed 1 1 x = ∫ t in 3..x, t ^ (-1/4) / (t * D t), which is at least
4 ^ (-1/4) / (4 * (1 + log x)) for x ≥ 4 (the integrand is nonnegative, and on [3, 4]
it is bounded below by that constant). Since log x = o(x ^ (1/4)), this is not O(x ^ (-1/4)).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro h
  have hlog : ∀ x : ℝ, ContinuousOn Real.log (Set.Icc 3 x) := fun x =>
    Real.continuousOn_log.mono (fun t ht => (show (0:ℝ) < t by linarith [ht.1]).ne')
  have hrp : ∀ x : ℝ, ContinuousOn (fun t : ℝ => t ^ (-(1/4 : ℝ))) (Set.Icc 3 x) := by
    intro x t ht
    exact (Real.continuousAt_rpow_const t _
      (Or.inl (show (0:ℝ) < t by linarith [ht.1]).ne')).continuousWithinAt
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => Real.log t + 1 + t ^ (-(1/4 : ℝ)) := ⟨_, rfl⟩
  have H := h 1 1 one_pos one_pos S
    (fun x hx => by
      rw [hS]
      exact ContinuousOn.intervalIntegrable_of_Icc hx
        (((hlog x).add continuousOn_const).add (hrp x)))
    ⟨1, fun t ht => by
      rw [hS]
      show |Real.log t + 1 + t ^ (-(1/4:ℝ)) - (1 * Real.log t + 1)| ≤ 1 * t ^ (-(1/4:ℝ))
      rw [show Real.log t + 1 + t ^ (-(1/4:ℝ)) - (1 * Real.log t + 1) = t ^ (-(1/4:ℝ)) by ring,
        one_mul]
      exact le_of_eq (abs_of_nonneg (Real.rpow_nonneg (by linarith) _))⟩
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (4:ℝ) ^ (-(1/4 : ℝ)) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; positivity
  have key : ∀ x : ℝ, 4 ≤ x →
      a / (4 * (1 + Real.log x)) ≤ OMA.S_mo_164803.I S x - OMA.S_mo_164803.claimed 1 1 x := by
    intro x hx
    have hx3 : (3:ℝ) ≤ x := by linarith
    have hpos : ∀ t ∈ Set.Icc (3:ℝ) x, 0 < t ∧ 1 ≤ 1 + Real.log x - Real.log t := by
      intro t ht
      have h0 : (0:ℝ) < t := by linarith [ht.1]
      exact ⟨h0, by linarith [Real.log_le_log h0 ht.2]⟩
    have hDc : ContinuousOn (fun t => t * (1 + Real.log x - Real.log t)) (Set.Icc 3 x) :=
      continuousOn_id.mul (continuousOn_const.sub (hlog x))
    have hDne : ∀ t ∈ Set.Icc (3:ℝ) x, t * (1 + Real.log x - Real.log t) ≠ 0 := by
      intro t ht
      have := hpos t ht
      exact (mul_pos this.1 (by linarith [this.2])).ne'
    have hgc : ContinuousOn (fun t => t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)))
        (Set.Icc 3 x) := (hrp x).div hDc hDne
    have h1c : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc 3 x) :=
      continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).1.ne')
    have h2c : ContinuousOn (fun t => 1 / (t * (1 + Real.log x - Real.log t))) (Set.Icc 3 x) :=
      continuousOn_const.div hDc hDne
    have hint1 : IntervalIntegrable (fun t : ℝ => (-1) * (1 / t)) MeasureTheory.volume 3 x :=
      ContinuousOn.intervalIntegrable_of_Icc hx3 (continuousOn_const.mul h1c)
    have hint2 : IntervalIntegrable
        (fun t => (1 * Real.log x + 1 + 1) * (1 / (t * (1 + Real.log x - Real.log t))))
        MeasureTheory.volume 3 x :=
      ContinuousOn.intervalIntegrable_of_Icc hx3 (continuousOn_const.mul h2c)
    have hintA : IntervalIntegrable
        (fun t => (-1) * (1 / t) +
          (1 * Real.log x + 1 + 1) * (1 / (t * (1 + Real.log x - Real.log t))))
        MeasureTheory.volume 3 x :=
      ContinuousOn.intervalIntegrable_of_Icc hx3
        ((continuousOn_const.mul h1c).add (continuousOn_const.mul h2c))
    have hintg : IntervalIntegrable
        (fun t => t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)))
        MeasureTheory.volume 3 x := ContinuousOn.intervalIntegrable_of_Icc hx3 hgc
    have hident : OMA.S_mo_164803.I S x - OMA.S_mo_164803.claimed 1 1 x =
        ∫ t in (3:ℝ)..x, t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
      subst hS
      have hcongr : (∫ t in (3:ℝ)..x,
            (Real.log t + 1 + t ^ (-(1/4:ℝ))) / (t * (1 + Real.log x - Real.log t))) =
          ∫ t in (3:ℝ)..x, ((-1) * (1 / t) +
            (1 * Real.log x + 1 + 1) * (1 / (t * (1 + Real.log x - Real.log t)))) +
            t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hx3] at ht
        have hD : (1 + Real.log x - Real.log t) ≠ 0 :=
          (show (0:ℝ) < 1 + Real.log x - Real.log t by linarith [(hpos t ht).2]).ne'
        simp only [div_eq_mul_inv, mul_inv]
        linear_combination (-t⁻¹) * (mul_inv_cancel₀ hD)
      simp only [OMA.S_mo_164803.I, OMA.S_mo_164803.claimed]
      rw [hcongr, intervalIntegral.integral_add hintA hintg,
        intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    have hgi34 : IntervalIntegrable
        (fun t => t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)))
        MeasureTheory.volume 3 4 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hgc.mono (Set.Icc_subset_Icc_right hx))
    have hgi4x : IntervalIntegrable
        (fun t => t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)))
        MeasureTheory.volume 4 x :=
      ContinuousOn.intervalIntegrable_of_Icc hx
        (hgc.mono (Set.Icc_subset_Icc_left (by norm_num)))
    rw [hident, ← intervalIntegral.integral_add_adjacent_intervals hgi34 hgi4x]
    have hnn : 0 ≤ ∫ t in (4:ℝ)..x, t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
      apply intervalIntegral.integral_nonneg hx
      intro t ht
      have h3t : t ∈ Set.Icc (3:ℝ) x := ⟨by linarith [ht.1], ht.2⟩
      exact div_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
        (mul_nonneg (by linarith [ht.1]) (by linarith [(hpos t h3t).2]))
    have hlow : (∫ _ in (3:ℝ)..4, a / (4 * (1 + Real.log x))) ≤
        ∫ t in (3:ℝ)..4, t ^ (-(1/4:ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hgi34
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hLt : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
      have hLtx : Real.log t ≤ Real.log x := Real.log_le_log ht0 (by linarith [ht.2])
      have hr : a ≤ t ^ (-(1/4:ℝ)) := by
        rw [ha_def]
        exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by norm_num)
      have hDpos : 0 < t * (1 + Real.log x - Real.log t) := mul_pos ht0 (by linarith)
      have hDle : t * (1 + Real.log x - Real.log t) ≤ 4 * (1 + Real.log x) := by
        nlinarith [mul_nonneg ht0.le hLt,
          mul_nonneg (by linarith [ht.2] : (0:ℝ) ≤ 4 - t) (by linarith : (0:ℝ) ≤ 1 + Real.log x)]
      exact div_le_div₀ (Real.rpow_nonneg ht0.le _) hr hDpos hDle
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    linarith
  obtain ⟨K, hK, hKw⟩ := H.exists_pos
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = a / (16 * K) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hεK : ε * (16 * K) = a := by
    rw [hε_def]
    linear_combination a * (inv_mul_cancel₀ hK.ne')
  have e1 := hKw.bound
  have e2 := Filter.eventually_ge_atTop (4:ℝ)
  have e3 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).bound hε
  have e4 := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).eventually_ge_atTop (1/ε)
  obtain ⟨x, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
  have h1' : ‖OMA.S_mo_164803.I S x - OMA.S_mo_164803.claimed 1 1 x‖ ≤
      K * ‖x ^ (-(1/4:ℝ))‖ := h1
  have h3' : ‖Real.log x‖ ≤ ε * ‖x ^ (1/4:ℝ)‖ := h3
  have h4' : 1 / ε ≤ x ^ (1/4:ℝ) := h4
  have h2' : (4:ℝ) ≤ x := h2
  have hu : 0 < x ^ (1/4:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hk := key x h2'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.rpow_neg (by linarith)] at h1'
  have hA : a / (4 * (1 + Real.log x)) ≤ K * (x ^ (1/4:ℝ))⁻¹ :=
    hk.trans ((le_abs_self _).trans h1')
  rw [div_le_iff₀ (by positivity)] at hA
  have hinv : x ^ (1/4:ℝ) * (x ^ (1/4:ℝ))⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
  have hB : a * x ^ (1/4:ℝ) ≤ 4 * K * (1 + Real.log x) :=
    calc a * x ^ (1/4:ℝ) ≤ K * (x ^ (1/4:ℝ))⁻¹ * (4 * (1 + Real.log x)) * x ^ (1/4:ℝ) :=
          mul_le_mul_of_nonneg_right hA hu.le
      _ = 4 * K * (1 + Real.log x) := by
          linear_combination (4 * K * (1 + Real.log x)) * hinv
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL, abs_of_pos hu] at h3'
  rw [div_le_iff₀ hε] at h4'
  have hε2 : ε * (16 * K) * x ^ (1/4:ℝ) = a * x ^ (1/4:ℝ) := by rw [hεK]
  have hm1 := mul_le_mul_of_nonneg_left h4' (by positivity : (0:ℝ) ≤ 4 * K)
  have hm2 := mul_le_mul_of_nonneg_left h3' (by positivity : (0:ℝ) ≤ 4 * K)
  have hau : 0 < a * x ^ (1/4:ℝ) := mul_pos ha hu
  linarith
