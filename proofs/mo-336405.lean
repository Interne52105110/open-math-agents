import OMAStatements.S_mo_336405
import Mathlib

/-!
# Hajlasz membership on the vertical line of the Heisenberg group

With `r n = radius n` and `h n = r n ^ 2`, the inequality `|r n - r m| ≤ √|h n - h m|` holds for
all nonnegative reals, so the constant function `1 / 2` is a Hajlasz gradient; all sums are
dominated by geometric series. For a curve `γ` differentiable at `0`, the distance from `γ (h n)`
to `γ 0` is at most `c * h n` for large `n`, so a Hajlasz gradient `g` would satisfy
`r n ≤ c * r n ^ 2 * (g n + g 0)`, that is `1 ≤ c * (r n * g n + r n * g 0)`; but `r n * g 0 → 0`
and `(r n * g n) ^ 2 = mass n * g n ^ 2 → 0` by summability, a contradiction.
-/

open OMA.S_mo_336405 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_336405.main := by
  have hr0 : radius 0 = 0 := rfl
  have hrs : ∀ n, radius (n + 1) = (1 / 2 : ℝ) ^ n := fun n => rfl
  have hrn : ∀ n, 0 ≤ radius n := by
    intro n
    cases n with
    | zero => rw [hr0]
    | succ k => rw [hrs]; positivity
  have hhs : ∀ n, height (n + 1) = ((1 / 2 : ℝ) ^ n) ^ 2 := by
    intro n
    unfold height
    rw [hrs]
  have hms : ∀ n, mass (n + 1) = ((1 / 2 : ℝ) ^ n) ^ 2 := fun n => hhs n
  have h00 : height 0 = 0 := by
    unfold height
    rw [hr0]
    norm_num
  have hq : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4) ^ n := by
    intro n
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hgeo : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  unfold InHajlasz
  refine ⟨⟨?_, fun _ => 1 / 2, fun _ => by norm_num, ?_, ?_⟩, ?_⟩
  · have h : Summable (fun n => mass (n + 1) * radius (n + 1) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeo
      · rw [hms, hrs]
        positivity
      · rw [hms, hrs, hq]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    exact (summable_nat_add_iff 1).mp h
  · have h : Summable (fun n => mass (n + 1) * (1 / 2 : ℝ) ^ 2) := by
      refine (hgeo.mul_right ((1 / 2 : ℝ) ^ 2)).congr (fun n => ?_)
      rw [hms, hq]
    exact (summable_nat_add_iff 1).mp h
  · intro n m
    show |radius n - radius m| ≤ Real.sqrt |height n - height m| * (1 / 2 + 1 / 2)
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h1, mul_one]
    apply Real.abs_le_sqrt
    unfold height
    have ha := hrn n
    have hb := hrn m
    rcases le_total (radius m) (radius n) with h | h
    · exact le_trans (by nlinarith) (le_abs_self _)
    · exact le_trans (by nlinarith) (neg_le_abs _)
  · intro γ hγ ⟨_, g, hg0, hsum, hineq⟩
    obtain ⟨c, hc⟩ := hγ.hasFDerivAt.isBigO_sub.bound
    obtain ⟨c', hcc, hc1⟩ : ∃ c' : ℝ, c ≤ c' ∧ 1 ≤ c' :=
      ⟨max c 1, le_max_left _ _, le_max_right _ _⟩
    have hc0 : 0 < c' := lt_of_lt_of_le one_pos hc1
    have hcne : c' ≠ 0 := hc0.ne'
    have hK : (0 : ℝ) < 1 / (2 * c') := by positivity
    have hsum' : Summable (fun n => ((1 / 2 : ℝ) ^ n * g (n + 1)) ^ 2) := by
      refine ((summable_nat_add_iff 1).mpr hsum).congr (fun n => ?_)
      rw [hms, mul_pow]
    have ht := hsum'.tendsto_atTop_zero
    have hρ : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hh : Tendsto (fun n : ℕ => height (n + 1)) atTop (𝓝 0) := by
      have h := hρ.pow 2
      rw [zero_pow two_ne_zero] at h
      exact Filter.Tendsto.congr (fun n => (hhs n).symm) h
    have e1 := hh.eventually hc
    have e2 : ∀ᶠ n in atTop, ((1 / 2 : ℝ) ^ n * g (n + 1)) ^ 2 < (1 / (2 * c')) ^ 2 :=
      ht.eventually (gt_mem_nhds (by positivity))
    have e3 : ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ n * g 0 < 1 / (2 * c') := by
      have h := hρ.mul_const (g 0)
      rw [zero_mul] at h
      exact h.eventually (gt_mem_nhds hK)
    obtain ⟨n, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
    have hρpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have hin : |radius (n + 1) - radius 0| ≤
        dist (γ (height (n + 1))) (γ (height 0)) * (g (n + 1) + g 0) := hineq (n + 1) 0
    rw [hrs, hr0, sub_zero, abs_of_pos hρpos, h00, dist_eq_norm] at hin
    have h1' : ‖γ (height (n + 1)) - γ 0‖ ≤ c * ((1 / 2 : ℝ) ^ n) ^ 2 := by
      have h := h1
      simp only [sub_zero, hhs] at h
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
      exact h
    have h2' : (1 / 2 : ℝ) ^ n * g (n + 1) < 1 / (2 * c') := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [mul_nonneg (sub_nonneg.mpr hcon) (add_nonneg (hK.le.trans hcon) hK.le)]
    have hGg : 0 ≤ g (n + 1) + g 0 := add_nonneg (hg0 _) (hg0 _)
    have s1 : ‖γ (height (n + 1)) - γ 0‖ * (g (n + 1) + g 0) ≤
        c' * ((1 / 2 : ℝ) ^ n) ^ 2 * (g (n + 1) + g 0) :=
      mul_le_mul_of_nonneg_right
        (h1'.trans (mul_le_mul_of_nonneg_right hcc (by positivity))) hGg
    have s2 : c' * ((1 / 2 : ℝ) ^ n) ^ 2 * (g (n + 1) + g 0) =
        c' * (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * g (n + 1) + (1 / 2 : ℝ) ^ n * g 0) := by
      ring
    have s4 : c' * (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * g (n + 1) + (1 / 2 : ℝ) ^ n * g 0) <
        c' * (1 / 2 : ℝ) ^ n * (2 * (1 / (2 * c'))) :=
      mul_lt_mul_of_pos_left (by linarith) (mul_pos hc0 hρpos)
    have s5 : c' * (1 / 2 : ℝ) ^ n * (2 * (1 / (2 * c'))) = (1 / 2 : ℝ) ^ n := by
      field_simp
    linarith
