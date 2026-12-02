import OMAStatements.S_mo_374511
import Mathlib

/-!
For `a = 1`, `b = 2` the two products are `n!` and `(n + 1)!`, so the general term of the series is
`x ^ n / (n + 1)!` and, for nonzero `x`, the series sums to `(exp x - 1) / x` by the exponential
series. The quotient in the statement is therefore `1 - exp (-x)` for nonzero `x`. It tends to `1`
at plus infinity and to minus infinity at minus infinity, and since the cocompact filter of the
reals contains the filter at minus infinity, it does not tend to `1` along the cocompact filter.
-/

private lemma mo_374511_p1 :
    ∀ n : ℕ, ∏ i ∈ Finset.range n, ((1 : ℝ) + (i : ℝ)) = (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma mo_374511_p2 :
    ∀ n : ℕ, ∏ i ∈ Finset.range n, ((2 : ℝ) + (i : ℝ)) = ((n + 1).factorial : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n + 1)]
    push_cast
    ring

private lemma mo_374511_M (x : ℝ) (hx : x ≠ 0) :
    OMA.S_mo_374511.M 1 2 x = (Real.exp x - 1) / x := by
  have h1 : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 : HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp x - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr h1
    simpa using h
  have h3 := h2.mul_left x⁻¹
  have h4 : OMA.S_mo_374511.M 1 2 x = x⁻¹ * (Real.exp x - 1) := by
    unfold OMA.S_mo_374511.M
    rw [← h3.tsum_eq]
    refine tsum_congr (fun n => ?_)
    rw [mo_374511_p1, mo_374511_p2]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    field_simp
    ring
  rw [h4, div_eq_inv_mul]

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_374511.main := by
  have hq : ∀ x : ℝ, x ≠ 0 →
      OMA.S_mo_374511.M 1 2 x /
        (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1)) =
        1 + -Real.exp (-x) := by
    intro x hx
    have he : Real.exp x ≠ 0 := Real.exp_ne_zero x
    rw [mo_374511_M x hx, show ((1 : ℝ) - 2) = -1 by norm_num, Real.rpow_neg_one,
      Real.Gamma_two, Real.Gamma_one, Real.exp_neg]
    field_simp
    ring
  have htop : Tendsto (fun x : ℝ => 1 + -Real.exp (-x)) atTop (𝓝 1) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.neg).const_add 1
    simpa using h
  have hbot : Tendsto (fun x : ℝ => 1 + -Real.exp (-x)) atBot atBot := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun x : ℝ => -Real.exp (-x)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp h1
    exact tendsto_atBot_add_const_left atBot 1 h2
  have hbot' : Tendsto (fun x : ℝ => OMA.S_mo_374511.M 1 2 x /
      (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))) atBot atBot := by
    refine hbot.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact (hq x hx.ne).symm
  refine ⟨htop.congr' ?_, hbot', fun h3 => ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hq x hx.ne').symm
  · exact not_tendsto_nhds_of_tendsto_atBot hbot' 1
      (h3.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left))
