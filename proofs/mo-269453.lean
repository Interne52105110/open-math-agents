import OMAStatements.S_mo_269453
import Mathlib

/-!
For `‖ξ‖ = 1` and `‖q‖ exp ‖z‖ < 1` the triple family `term q ξ k (m,d) * z^k` is absolutely
summable (its norm sums over `k` to `(‖q‖^(m+1))^d / d * exp (d ‖z‖) ≤ ρ^m ρ^d` with
`ρ = ‖q‖ exp ‖z‖`). Summing first over `k` gives `(ξ e^z q^(m+1))^d / d`, then over `d` gives
`-log (1 - ξ e^z q^(m+1))`. Hence the exponent of the claim is the sum over `m` of
`log (1 - e^w q^(m+1)) + log (1 - e^(-w) q^(m+1)) - 2 log (1 - q^(m+1))`, `w = a + z`, and
`HasSum.cexp` turns it into the product of the factors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269453.main := by
  intro q hq
  have hexpC : ∀ x : ℂ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℂ)) (Complex.exp x) := by
    intro x
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hexpR : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    intro x
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hcore : ∀ ξ z : ℂ, ‖ξ‖ = 1 → ‖q‖ * Real.exp ‖z‖ < 1 →
      Summable (fun p : (ℕ × ℕ) × ℕ => OMA.S_mo_269453.term q ξ p.2 p.1 * z ^ p.2) ∧
      Summable (fun k => OMA.S_mo_269453.coeff q ξ k * z ^ k) ∧
      (∀ m : ℕ, ‖ξ * Complex.exp z * q ^ (m + 1)‖ < 1) ∧
      HasSum (fun m : ℕ => -Complex.log (1 - ξ * Complex.exp z * q ^ (m + 1)))
        (OMA.S_mo_269453.series q ξ z) := by
    intro ξ z hξ hρ
    have h0 : 0 ≤ ‖q‖ * Real.exp ‖z‖ := by positivity
    have hnorm : ∀ p : (ℕ × ℕ) × ℕ, ‖OMA.S_mo_269453.term q ξ p.2 p.1 * z ^ p.2‖ =
        (‖q‖ ^ (p.1.1 + 1)) ^ p.1.2 / (p.1.2 : ℝ) *
          ((p.1.2 : ℝ) ^ p.2 / (Nat.factorial p.2 : ℝ)) * ‖z‖ ^ p.2 := by
      intro p
      simp only [OMA.S_mo_269453.term, norm_mul, norm_div, norm_pow, Complex.norm_natCast, hξ,
        one_mul]
    have hnn : ∀ p : (ℕ × ℕ) × ℕ, (0 : ℝ) ≤ (‖q‖ ^ (p.1.1 + 1)) ^ p.1.2 / (p.1.2 : ℝ) *
          ((p.1.2 : ℝ) ^ p.2 / (Nat.factorial p.2 : ℝ)) * ‖z‖ ^ p.2 := fun p => by positivity
    have hval : ∀ md : ℕ × ℕ, ∑' k : ℕ, (‖q‖ ^ (md.1 + 1)) ^ md.2 / (md.2 : ℝ) *
          ((md.2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ‖z‖ ^ k =
        (‖q‖ ^ (md.1 + 1)) ^ md.2 / (md.2 : ℝ) * Real.exp ((md.2 : ℝ) * ‖z‖) := by
      intro md
      have e : (fun k : ℕ => (‖q‖ ^ (md.1 + 1)) ^ md.2 / (md.2 : ℝ) *
          ((md.2 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ‖z‖ ^ k) = fun k : ℕ =>
          (‖q‖ ^ (md.1 + 1)) ^ md.2 / (md.2 : ℝ) *
            (((md.2 : ℝ) * ‖z‖) ^ k / (Nat.factorial k : ℝ)) := by
        funext k
        rw [mul_pow]
        ring
      rw [e]
      exact ((hexpR _).mul_left _).tsum_eq
    have hbound : ∀ m d : ℕ, (‖q‖ ^ (m + 1)) ^ d / (d : ℝ) * Real.exp ((d : ℝ) * ‖z‖) ≤
        (‖q‖ * Real.exp ‖z‖) ^ m * (‖q‖ * Real.exp ‖z‖) ^ d := by
      intro m d
      rcases Nat.eq_zero_or_pos d with hd | hd
      · have hd' : ((d : ℕ) : ℝ) = 0 := by exact_mod_cast hd
        rw [hd', div_zero, zero_mul]
        positivity
      · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        calc (‖q‖ ^ (m + 1)) ^ d / (d : ℝ) * Real.exp ((d : ℝ) * ‖z‖)
            ≤ (‖q‖ ^ (m + 1)) ^ d * Real.exp ((d : ℝ) * ‖z‖) :=
              mul_le_mul_of_nonneg_right (div_le_self (by positivity) hd1) (Real.exp_pos _).le
          _ = (‖q‖ ^ (m + 1) * Real.exp ‖z‖) ^ d := by rw [mul_pow, ← Real.exp_nat_mul]
          _ ≤ ((‖q‖ * Real.exp ‖z‖) ^ (m + 1)) ^ d := by
              gcongr
              rw [mul_pow]
              gcongr
              exact le_self_pow₀ (Real.one_le_exp (norm_nonneg z)) (Nat.succ_ne_zero m)
          _ = (‖q‖ * Real.exp ‖z‖) ^ ((m + 1) * d) := by rw [← pow_mul]
          _ ≤ (‖q‖ * Real.exp ‖z‖) ^ (m + d) :=
              pow_le_pow_of_le_one h0 hρ.le (by nlinarith)
          _ = (‖q‖ * Real.exp ‖z‖) ^ m * (‖q‖ * Real.exp ‖z‖) ^ d := pow_add _ _ _
    have hgeo : Summable (fun md : ℕ × ℕ =>
        (‖q‖ * Real.exp ‖z‖) ^ md.1 * (‖q‖ * Real.exp ‖z‖) ^ md.2) :=
      (summable_geometric_of_lt_one h0 hρ).mul_of_nonneg (summable_geometric_of_lt_one h0 hρ)
        (fun n => pow_nonneg h0 n) (fun n => pow_nonneg h0 n)
    have hB : Summable (fun p : (ℕ × ℕ) × ℕ => (‖q‖ ^ (p.1.1 + 1)) ^ p.1.2 / (p.1.2 : ℝ) *
          ((p.1.2 : ℝ) ^ p.2 / (Nat.factorial p.2 : ℝ)) * ‖z‖ ^ p.2) := by
      rw [summable_prod_of_nonneg hnn]
      refine ⟨fun md => ?_, ?_⟩
      · refine ((hexpR ((md.2 : ℝ) * ‖z‖)).summable.mul_left
          ((‖q‖ ^ (md.1 + 1)) ^ md.2 / (md.2 : ℝ))).congr (fun k => ?_)
        rw [mul_pow]
        ring
      · refine Summable.congr ?_ (fun md => (hval md).symm)
        exact Summable.of_nonneg_of_le (fun md => by positivity)
          (fun md => hbound md.1 md.2) hgeo
    have hA : Summable (fun p : (ℕ × ℕ) × ℕ => OMA.S_mo_269453.term q ξ p.2 p.1 * z ^ p.2) :=
      Summable.of_norm (hB.congr (fun p => (hnorm p).symm))
    have hinner : ∀ md : ℕ × ℕ, HasSum (fun k => OMA.S_mo_269453.term q ξ k md * z ^ k)
        ((ξ * Complex.exp z * q ^ (md.1 + 1)) ^ md.2 / (md.2 : ℂ)) := by
      intro md
      have h := (hexpC ((md.2 : ℂ) * z)).mul_left ((ξ * q ^ (md.1 + 1)) ^ md.2 / (md.2 : ℂ))
      have e1 : (fun k => OMA.S_mo_269453.term q ξ k md * z ^ k) = fun k : ℕ =>
          (ξ * q ^ (md.1 + 1)) ^ md.2 / (md.2 : ℂ) *
            (((md.2 : ℂ) * z) ^ k / (k.factorial : ℂ)) := by
        funext k
        simp only [OMA.S_mo_269453.term, mul_pow]
        ring
      have e2 : (ξ * q ^ (md.1 + 1)) ^ md.2 / (md.2 : ℂ) * Complex.exp ((md.2 : ℂ) * z) =
          (ξ * Complex.exp z * q ^ (md.1 + 1)) ^ md.2 / (md.2 : ℂ) := by
        rw [Complex.exp_nat_mul]
        simp only [mul_pow]
        ring
      rw [e1, ← e2]
      exact h
    have hv : ∀ m : ℕ, ‖ξ * Complex.exp z * q ^ (m + 1)‖ < 1 := by
      intro m
      rw [norm_mul, norm_mul, hξ, one_mul, Complex.norm_exp, norm_pow]
      refine lt_of_le_of_lt (mul_le_mul (Real.exp_le_exp.mpr (Complex.re_le_norm z))
        (pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero m)) (by positivity)
        (Real.exp_pos _).le) ?_
      rw [mul_comm]
      exact hρ
    have hP : Summable (fun md : ℕ × ℕ =>
        (ξ * Complex.exp z * q ^ (md.1 + 1)) ^ md.2 / (md.2 : ℂ)) :=
      hA.prod.congr (fun md => (hinner md).tsum_eq)
    have hlog : HasSum (fun m : ℕ => -Complex.log (1 - ξ * Complex.exp z * q ^ (m + 1)))
        (∑' md : ℕ × ℕ, (ξ * Complex.exp z * q ^ (md.1 + 1)) ^ md.2 / (md.2 : ℂ)) := by
      have hfib : ∀ m : ℕ, HasSum (fun d : ℕ => (ξ * Complex.exp z * q ^ (m + 1)) ^ d / (d : ℂ))
          (-Complex.log (1 - ξ * Complex.exp z * q ^ (m + 1))) :=
        fun m => Complex.hasSum_taylorSeries_neg_log (hv m)
      exact HasSum.prod_fiberwise hP.hasSum hfib
    have hseries : OMA.S_mo_269453.series q ξ z =
        ∑' md : ℕ × ℕ, (ξ * Complex.exp z * q ^ (md.1 + 1)) ^ md.2 / (md.2 : ℂ) := by
      unfold OMA.S_mo_269453.series
      calc ∑' k, OMA.S_mo_269453.coeff q ξ k * z ^ k
          = ∑' k, ∑' md : ℕ × ℕ, OMA.S_mo_269453.term q ξ k md * z ^ k :=
            tsum_congr (fun k => tsum_mul_right.symm)
        _ = ∑' md : ℕ × ℕ, ∑' k, OMA.S_mo_269453.term q ξ k md * z ^ k :=
            (hA : Summable (Function.uncurry fun (md : ℕ × ℕ) (k : ℕ) =>
              OMA.S_mo_269453.term q ξ k md * z ^ k)).tsum_comm
        _ = _ := tsum_congr (fun md => (hinner md).tsum_eq)
    refine ⟨hA, hA.prod_symm.prod.congr (fun k => ?_), hv, ?_⟩
    · show ∑' md : ℕ × ℕ, OMA.S_mo_269453.term q ξ k md * z ^ k =
        OMA.S_mo_269453.coeff q ξ k * z ^ k
      exact tsum_mul_right
    rw [hseries]
    exact hlog
  constructor
  · intro ξ hξ k
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ ‖q‖ * Real.exp s < 1 := by
      refine ⟨Real.log (2 / (1 + ‖q‖)), Real.log_pos ?_, ?_⟩
      · rw [lt_div_iff₀ (by positivity)]
        linarith
      · rw [Real.exp_log (by positivity), mul_div_assoc', div_lt_one (by positivity)]
        linarith
    have hz : ‖q‖ * Real.exp ‖(s : ℂ)‖ < 1 := by
      rw [Complex.norm_of_nonneg hs0.le]
      exact hs
    obtain ⟨hA, -, -, -⟩ := hcore ξ s hξ hz
    have hzk : ((s : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs0.ne')
    exact ((hA.prod_symm.prod_factor k).mul_right ((s : ℂ) ^ k)⁻¹).congr
      (fun md => mul_inv_cancel_right₀ hzk _)
  · intro a z ha hz
    have hea : ‖Complex.exp a‖ = 1 := by rw [Complex.norm_exp, ha, Real.exp_zero]
    have hea' : ‖Complex.exp (-a)‖ = 1 := by
      rw [Complex.norm_exp, Complex.neg_re, ha, neg_zero, Real.exp_zero]
    have hz' : ‖q‖ * Real.exp ‖-z‖ < 1 := by
      rw [norm_neg]
      exact hz
    have hz0 : ‖q‖ * Real.exp ‖(0 : ℂ)‖ < 1 := by
      rw [norm_zero, Real.exp_zero, mul_one]
      exact hq
    obtain ⟨-, hs1, hv1, hl1⟩ := hcore (Complex.exp a) z hea hz
    obtain ⟨-, hs2, hv2, hl2⟩ := hcore (Complex.exp (-a)) (-z) hea' hz'
    obtain ⟨-, -, hv0, hl0⟩ := hcore 1 0 norm_one hz0
    have hc0 : OMA.S_mo_269453.series q 1 0 = OMA.S_mo_269453.coeff q 1 0 := by
      unfold OMA.S_mo_269453.series
      rw [tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, mul_zero]), pow_zero, mul_one]
    have hne : ∀ u : ℂ, ‖u‖ < 1 → 1 - u ≠ 0 := by
      intro u hu h
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at hu
      exact lt_irrefl _ hu
    set ℓ : ℕ → ℂ := fun m => Complex.log (1 - Complex.exp (a + z) * q ^ (m + 1)) +
      Complex.log (1 - Complex.exp (-a + -z) * q ^ (m + 1)) -
      2 * Complex.log (1 - q ^ (m + 1)) with hℓ
    have h3 := ((hl0.mul_left 2).sub hl1).sub hl2
    rw [hc0] at h3
    have hS : HasSum ℓ (2 * OMA.S_mo_269453.coeff q 1 0 -
        OMA.S_mo_269453.series q (Complex.exp a) z -
        OMA.S_mo_269453.series q (Complex.exp (-a)) (-z)) := by
      refine h3.congr_fun (fun m => ?_)
      simp only [hℓ, Complex.exp_zero, one_mul, ← Complex.exp_add]
      ring
    have hfac : Complex.exp ∘ ℓ = OMA.S_mo_269453.factor q (a + z) := by
      funext m
      have hA1 := hv1 m
      have hA2 := hv2 m
      have hA0 := hv0 m
      rw [← Complex.exp_add] at hA1 hA2
      rw [Complex.exp_zero, one_mul, one_mul] at hA0
      simp only [Function.comp_apply, hℓ, OMA.S_mo_269453.factor]
      rw [Complex.exp_sub, Complex.exp_add (Complex.log _), Complex.exp_log (hne _ hA1),
        Complex.exp_log (hne _ hA2), two_mul, Complex.exp_add (Complex.log _),
        Complex.exp_log (hne _ hA0),
        neg_add]
      ring
    have hprod : HasProd (OMA.S_mo_269453.factor q (a + z)) (Complex.exp
        (2 * OMA.S_mo_269453.coeff q 1 0 - OMA.S_mo_269453.series q (Complex.exp a) z -
          OMA.S_mo_269453.series q (Complex.exp (-a)) (-z))) := by
      rw [← hfac]
      exact hS.cexp
    refine ⟨hs1, hs2, hprod.multipliable, ?_⟩
    unfold OMA.S_mo_269453.theta
    rw [hprod.tprod_eq]
