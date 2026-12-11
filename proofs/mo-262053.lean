import OMAStatements.S_mo_262053
import Mathlib

/-!
On the open cube the product `p` of the coordinates lies in `(0, 1)` (here `0 < n` is used), so
`-log (1 - p) / p = ∑ p ^ k / (k + 1)`. In `ℝ≥0∞` the `m`-th power of a series is the sum over
`k : Fin m → ℕ` of the products of the terms (induction on `m`), which gives the integrand as a
sum of the monomials `(∏ 1 / (k j + 1)) * ∏ x i ^ (∑ k j)`. The integral and the sum are
exchanged by monotone convergence, and each monomial is integrated coordinatewise:
`∫ t in (0,1), t ^ S = 1 / (S + 1)`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_262053.main := by
  intro n m hn
  have hpow : ∀ (a : ℕ → ENNReal) (m : ℕ),
      (∑' k, a k) ^ m = ∑' k : Fin m → ℕ, ∏ j, a (k j) := by
    intro a m
    induction m with
    | zero =>
      rw [pow_zero]
      simp
    | succ m ih =>
      calc (∑' k, a k) ^ (m + 1)
          = (∑' k : Fin m → ℕ, ∏ j, a (k j)) * ∑' k, a k := by rw [pow_succ, ih]
        _ = ∑' k0 : ℕ, ∑' k : Fin m → ℕ, a k0 * ∏ j, a (k j) := by
            rw [mul_comm, ← ENNReal.tsum_mul_right]
            simp_rw [← ENNReal.tsum_mul_left]
        _ = ∑' c : ℕ × (Fin m → ℕ), a c.1 * ∏ j, a (c.2 j) :=
            (ENNReal.tsum_prod (f := fun (k0 : ℕ) (k : Fin m → ℕ) => a k0 * ∏ j, a (k j))).symm
        _ = ∑' c : ℕ × (Fin m → ℕ),
              ∏ j, a (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ) c j) := by
            refine tsum_congr fun c => ?_
            rw [Fin.prod_univ_succ]
            rfl
        _ = ∑' k : Fin (m + 1) → ℕ, ∏ j, a (k j) :=
            (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).tsum_eq (fun k => ∏ j, a (k j))
  have hcube : MeasurableSet (Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hcont : ∀ (c : ℝ) (S : ℕ), Continuous (fun x : Fin n → ℝ => c * ∏ i, x i ^ S) :=
    fun c S => continuous_const.mul
      (continuous_finsetProd _ fun i _ => (continuous_apply i).pow S)
  have hsub : (Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ⊆
      Set.Icc (0 : Fin n → ℝ) 1 := by
    intro x hx
    exact ⟨fun i => (hx i (Set.mem_univ i)).1.le, fun i => (hx i (Set.mem_univ i)).2.le⟩
  have hI : ∀ S : ℕ, ∫ x in (Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) 1),
      ∏ i, x i ^ S = (1 / ((S : ℝ) + 1)) ^ n := by
    intro S
    rw [volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_pow (fun t : ℝ => t ^ S), Fintype.card_fin]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  have hA : Set.EqOn
      (fun x : Fin n → ℝ => ENNReal.ofReal ((-Real.log (1 - ∏ i, x i) / (∏ i, x i)) ^ m))
      (fun x : Fin n → ℝ => ∑' k : Fin m → ℕ,
        ENNReal.ofReal ((∏ j, (1 / ((k j : ℝ) + 1))) * ∏ i, x i ^ (∑ j, k j)))
      (Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    beta_reduce
    have hxi : ∀ i, 0 < x i ∧ x i < 1 := fun i => hx i (Set.mem_univ i)
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ∏ i, x i := ⟨_, rfl⟩
    rw [← hp]
    have hp0 : 0 < p := by
      rw [hp]
      exact Finset.prod_pos fun i _ => (hxi i).1
    have hp1 : p < 1 := by
      have h2 : ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), x i ≤ 1 :=
        Finset.prod_le_one (fun i _ => (hxi i).1.le) (fun i _ => (hxi i).2.le)
      rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (hxi _).1.le h2) (hxi _).2
    have hs : HasSum (fun k : ℕ => p ^ k / ((k : ℝ) + 1)) (-Real.log (1 - p) / p) := by
      have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := p)
        (by rw [abs_of_pos hp0]; exact hp1)).div_const p
      have h3 : ∀ k : ℕ, p ^ (k + 1) / ((k : ℝ) + 1) / p = p ^ k / ((k : ℝ) + 1) := fun k => by
        rw [pow_succ, div_div, mul_div_mul_right _ _ hp0.ne']
      simp only [h3] at h
      exact h
    have hnonneg : ∀ k : ℕ, 0 ≤ p ^ k / ((k : ℝ) + 1) :=
      fun k => div_nonneg (pow_nonneg hp0.le k) (by positivity)
    have hy : 0 ≤ -Real.log (1 - p) / p :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) hp0.le
    rw [ENNReal.ofReal_pow hy, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg hs.summable,
      hpow]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => hnonneg (k j))]
    congr 1
    rw [Finset.prod_pow, ← hp, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  unfold OMA.S_mo_262053.K
  rw [setLIntegral_congr_fun hcube hA,
    lintegral_tsum (fun k => ((hcont _ _).measurable.ennreal_ofReal).aemeasurable)]
  refine tsum_congr fun k => ?_
  have hc : 0 ≤ ∏ j, (1 / ((k j : ℝ) + 1)) :=
    Finset.prod_nonneg fun j _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont _ _).integrableOn_Icc.mono_set hsub)
      (ae_restrict_of_forall_mem hcube fun x hx =>
        mul_nonneg hc (Finset.prod_nonneg fun i _ => pow_nonneg (hx i (Set.mem_univ i)).1.le _)),
    integral_const_mul, hI, Nat.cast_sum]
  congr 1
  ring
