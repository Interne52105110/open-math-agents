import OMAStatements.S_mo_297274
import Mathlib

/-!
With M = 2 log (|T| + 2) = 2 log (2 cosh (L/2) + 2) one has L ≤ M ≤ L + 2 log 4.
Either side of the equivalence forces r to tend to infinity (the sums over F of L or M
tend to infinity while their quotients by r stay bounded), so (M - L) / r tends to 0
and the two coordinatewise limits agree.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_297274.main := by
  intro A I p L T F hL hT hsum r hr v _
  have key : ∀ s i, L s i ≤ 2 * Real.log (|T s i| + 2) ∧
      2 * Real.log (|T s i| + 2) ≤ L s i + 2 * Real.log 4 := by
    intro s i
    have hl := hL s i
    rw [hT s i, Real.cosh_eq]
    have he : 0 < Real.exp (L s i / 2) := Real.exp_pos _
    have he' : 0 < Real.exp (-(L s i / 2)) := Real.exp_pos _
    have h1 : 1 ≤ Real.exp (L s i / 2) := Real.one_le_exp (by linarith)
    have h2 : Real.exp (-(L s i / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hpos : 0 < 2 * ((Real.exp (L s i / 2) + Real.exp (-(L s i / 2))) / 2) + 2 := by
      positivity
    constructor
    · have := Real.log_le_log he
        (show Real.exp (L s i / 2) ≤
          2 * ((Real.exp (L s i / 2) + Real.exp (-(L s i / 2))) / 2) + 2 by linarith)
      rw [Real.log_exp] at this
      linarith
    · have := Real.log_le_log hpos
        (show 2 * ((Real.exp (L s i / 2) + Real.exp (-(L s i / 2))) / 2) + 2 ≤
          4 * Real.exp (L s i / 2) by linarith)
      rw [Real.log_mul (by norm_num) he.ne', Real.log_exp] at this
      linarith
  have hR : ∀ N : A → I → ℝ, (∀ s i, L s i ≤ N s i) →
      (∀ i, Tendsto (fun s => N s i / r s) p (𝓝 (v i))) → Tendsto r p atTop := by
    intro N hN h
    have hS : Tendsto (fun s => ∑ i ∈ F, N s i / r s) p (𝓝 (∑ i ∈ F, v i)) :=
      tendsto_finsetSum F (fun i _ => h i)
    have hc0 : (0 : ℝ) < max (∑ i ∈ F, v i + 1) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hev := (tendsto_order.1 hS).2 _ (lt_add_one (∑ i ∈ F, v i))
    have hNsum : Tendsto (fun s => ∑ i ∈ F, N s i) p atTop :=
      tendsto_atTop_mono (fun s => Finset.sum_le_sum fun i _ => hN s i) hsum
    have h3 := hNsum.atTop_div_const hc0
    refine tendsto_atTop_mono' p ?_ h3
    filter_upwards [hev] with s hs
    rw [← Finset.sum_div, div_lt_iff₀ (hr s)] at hs
    rw [div_le_iff₀ hc0]
    nlinarith [le_max_left (∑ i ∈ F, v i + 1) 1, hr s]
  have hD : Tendsto r p atTop → ∀ i,
      Tendsto (fun s => 2 * Real.log (|T s i| + 2) / r s - L s i / r s) p (𝓝 0) := by
    intro hr' i
    have hc : Tendsto (fun s => 2 * Real.log 4 / r s) p (𝓝 0) := hr'.const_div_atTop _
    refine squeeze_zero (fun s => ?_) (fun s => ?_) hc
    · rw [← sub_div]
      exact div_nonneg (by linarith [(key s i).1]) (hr s).le
    · rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [(key s i).2]) (hr s).le
  constructor
  · intro h i
    have hr' := hR L (fun _ _ => le_rfl) h
    have := (h i).add (hD hr' i)
    rw [add_zero] at this
    exact Tendsto.congr (fun s => by ring) this
  · intro h i
    have hr' := hR (fun s i => 2 * Real.log (|T s i| + 2)) (fun s i => (key s i).1) h
    have := (h i).sub (hD hr' i)
    rw [sub_zero] at this
    exact Tendsto.congr (fun s => by ring) this
