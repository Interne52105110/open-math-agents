import OMAStatements.S_mo_333226
import Mathlib

/-!
For a monomial, substitute a power of x into the Abel limit and divide by
a geometric sum. Extend by addition and use uniform polynomial approximation.
Nonnegativity controls the error by the Abel mass times the uniform error.
-/

open Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_333226.main := by
  intro a L g ha hs hL hg
  let F := 𝓝[<] (1 : ℝ)
  let A := fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i
  let W := fun (f : ℝ → ℝ) (x : ℝ) (i : ℕ) => a i * x ^ i * f (x ^ i)
  let T := fun f x => (1 - x) * ∑' i, W f x i
  let I := fun f : ℝ → ℝ => ∫ t in (0 : ℝ)..1, f t
  change Tendsto A F (𝓝 L) at hL
  change Tendsto (T g) F (𝓝 (L * I g))
  have ev : ∀ᶠ x in F, x ∈ Ico (0 : ℝ) 1 :=
    (eventually_ge_nhds (show (0 : ℝ) < 1 by norm_num) |>.filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hp (p : Polynomial ℝ) :
      (∀ x ∈ Ico (0 : ℝ) 1, Summable (W (fun t => p.eval t) x)) ∧
      Tendsto (T (fun t => p.eval t)) F (𝓝 (L * I (fun t => p.eval t))) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have he (x : ℝ) : W (fun t => (p + q).eval t) x =
          fun i => W (fun t => p.eval t) x i + W (fun t => q.eval t) x i := by
        funext i
        simp [W, mul_add]
      constructor
      · intro x hx
        rw [he]
        exact (hp.1 x hx).add (hq.1 x hx)
      · have hi : I (fun t => (p + q).eval t) = I (fun t => p.eval t) + I (fun t => q.eval t) := by
          simp only [I, Polynomial.eval_add]
          exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
            (q.continuous.intervalIntegrable _ _)
        rw [hi, mul_add]
        apply (hp.2.add hq.2).congr'
        filter_upwards [ev] with x hx
        dsimp only [T]
        rw [he, (hp.1 x hx).tsum_add (hq.1 x hx), mul_add]
    | monomial n c =>
      let S := fun x : ℝ => ∑ i ∈ Finset.range (n + 1), x ^ i
      have hm (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : x ^ (n + 1) ∈ Ico (0 : ℝ) 1 :=
        ⟨pow_nonneg hx.1 _, pow_lt_one₀ hx.1 hx.2 (Nat.succ_ne_zero n)⟩
      have he (x : ℝ) : W (fun t => (Polynomial.monomial n c).eval t) x =
          fun i => a i * (x ^ (n + 1)) ^ i * c := by
        funext i
        simp only [W, Polynomial.eval_monomial, ← pow_mul, mul_comm i n,
          pow_add]
        ring
      constructor
      · intro x hx
        rw [he]
        exact (hs _ (hm x hx)).mul_right c
      · have ht : Tendsto (fun x : ℝ => x ^ (n + 1)) F F := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨?_, ev.mono fun x hx => (hm x hx).2⟩
          have h : Continuous (fun x : ℝ => x ^ (n + 1)) := by fun_prop
          simpa using (h.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
        have hS : Tendsto S F (𝓝 ((n : ℝ) + 1)) := by
          have h : Continuous S := by unfold S; fun_prop
          simpa [S] using (h.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
        have hi : L * I (fun t => (Polynomial.monomial n c).eval t) =
            L / ((n : ℝ) + 1) * c := by
          simp [I, Polynomial.eval_monomial, intervalIntegral.integral_const_mul,
            integral_pow]
          ring
        rw [hi]
        apply (((hL.comp ht).div hS (by positivity)).mul_const c).congr'
        filter_upwards [ev] with x hx
        have hne : S x ≠ 0 := by
          intro h
          have h' : S x * (1 - x) = 1 - x ^ (n + 1) := geom_sum_mul_neg _ _
          rw [h, zero_mul] at h'
          exact (sub_pos.mpr (hm x hx).2).ne h'
        dsimp only [Pi.div_apply, Function.comp_def, A, T]
        have hsx : S x * (1 - x) = 1 - x ^ (n + 1) := geom_sum_mul_neg _ _
        rw [he, tsum_mul_right, ← hsx, mul_assoc (S x), mul_div_cancel_left₀ _ hne,
          mul_assoc]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * |L| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p, hnear⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hd
  let f := fun t => p.eval t
  have hi : |I f - I g| ≤ δ := by
    unfold I
    rw [← intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
      (hg.intervalIntegrable_of_Icc zero_le_one)]
    have b : ‖∫ t in (0 : ℝ)..1, f t - g t‖ ≤ δ * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le zero_le_one]
      intro t ht
      exact (Real.norm_eq_abs _).trans_le (hnear t ⟨ht.1.le, ht.2⟩).le
    simpa [Real.norm_eq_abs] using b
  have lim : Tendsto (fun x => A x * δ + |T f x - L * I f| + |L| * δ) F
      (𝓝 (L * δ + |L * I f - L * I f| + |L| * δ)) :=
    ((hL.mul_const δ).add ((hp p).2.sub_const (L * I f)).abs).add_const _
  have small : L * δ + |L * I f - L * I f| + |L| * δ < ε := by
    have e : δ * (2 * |L| + 1) = ε := div_mul_cancel₀ _ (by positivity)
    rw [sub_self, abs_zero]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self L) hd.le]
  filter_upwards [ev, lim.eventually (gt_mem_nhds small)] with x hx hsmall
  let d := fun i => W f x i - W g x i
  have b (i : ℕ) : ‖d i‖ ≤ a i * x ^ i * δ := by
    dsimp only [d, W]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (ha i) (pow_nonneg hx.1 i))]
    exact mul_le_mul_of_nonneg_left (hnear _ ⟨pow_nonneg hx.1 i,
      pow_le_one₀ hx.1 hx.2.le⟩).le (mul_nonneg (ha i) (pow_nonneg hx.1 i))
  have sm := (hs x hx).mul_right δ
  have sd : Summable d := Summable.of_norm_bounded sm b
  have bd := (norm_tsum_le_tsum_norm sd.norm).trans (sd.norm.tsum_le_tsum b sm)
  rw [Real.norm_eq_abs, tsum_mul_right] at bd
  have sf : Summable (W f x) := (hp p).1 x hx
  have sg : Summable (W g x) := by
    simpa [d] using sf.sub sd
  have err : |T f x - T g x| ≤ A x * δ := by
    dsimp only [T, A]
    rw [← mul_sub, ← sf.tsum_sub sg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2.le),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr hx.2.le)
  rw [Real.dist_eq]
  have bi : |L * I f - L * I g| ≤ |L| * δ := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg L)
  change A x * δ + |T f x - L * I f| + |L| * δ < ε at hsmall
  rw [abs_le] at err bi
  rw [abs_lt]
  constructor <;> linarith [le_abs_self (T f x - L * I f), neg_le_abs (T f x - L * I f)]
