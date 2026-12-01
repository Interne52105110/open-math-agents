import OMAStatements.S_mo_106920
import Mathlib

/-!
Take `ρ t = t⁴ / 4` and the data `x = (-1, 1)`. The weights are `(x i - m)²` and one step of the iteration is
`m ↦ -2 m / (1 + m²)`. The hypotheses give `m 0 ∉ {-1, 0, 1}`, and this is preserved, so all weights stay
positive. A limit `L` would satisfy `L = -2 L / (1 + L²)`, hence `L = 0`; but from the first step on
`|m k| ≤ 1` and `|m k|` is nondecreasing, so `|m k| ≥ |m 1| > 0`.
-/

open OMA.S_mo_106920 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_106920.main := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun t => 1 / 4 * t ^ 4 := ⟨_, rfl⟩
  have hderiv : ∀ s : ℝ, deriv ρ s = s ^ 3 := by
    intro s
    rw [hρ, ((hasDerivAt_pow 4 s).const_mul (1 / 4 : ℝ)).deriv]
    push_cast
    ring
  have hw : ∀ xi m : ℝ, xi ≠ m → irlsWeight ρ xi m = (xi - m) ^ 2 := by
    intro xi m hne
    have habs : |xi - m| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hne)
    unfold OMA.S_mo_106920.irlsWeight
    rw [hderiv, ← sq_abs (xi - m), div_eq_iff habs]
    ring
  have hstep : ∀ m : ℝ, m ≠ -1 → m ≠ 1 → irlsStep ρ ![-1, 1] m = -2 * m / (1 + m ^ 2) := by
    intro m h1 h2
    have hd : (1 : ℝ) + m ^ 2 ≠ 0 := by positivity
    have hd2 : (-1 - m) ^ 2 + (1 - m) ^ 2 ≠ 0 :=
      ne_of_gt (by nlinarith [sq_nonneg (1 - m), sq_nonneg (-1 - m), sq_nonneg m])
    unfold OMA.S_mo_106920.irlsStep
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hw (-1) m (Ne.symm h1), hw 1 m (Ne.symm h2), div_eq_div_iff hd2 hd]
    ring
  refine ⟨ρ, ?_, ?_, ?_, ![-1, 1], ?_⟩
  · rw [hρ]
    exact (Even.convexOn_pow (𝕜 := ℝ) (n := 4) ⟨2, rfl⟩).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  · rw [hρ]
    fun_prop
  · rw [hρ]
    intro a ha b _ hab
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 4) (by norm_num)
  · intro m hrec hm0 hgrad
    have hm0a : m 0 ≠ -1 := by
      have h := hm0 0
      simpa using h
    have hm0b : m 0 ≠ 1 := by
      have h := hm0 1
      simpa using h
    have hm00 : m 0 ≠ 0 := by
      intro h0
      apply hgrad
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hw (-1) (m 0) (Ne.symm hm0a), hw 1 (m 0) (Ne.symm hm0b), h0]
      norm_num
    have inv : ∀ k, m k ≠ 0 ∧ m k ≠ -1 ∧ m k ≠ 1 := by
      intro k
      induction k with
      | zero => exact ⟨hm00, hm0a, hm0b⟩
      | succ k ih =>
        obtain ⟨a0, a1, a2⟩ := ih
        have hd : (1 : ℝ) + m k ^ 2 ≠ 0 := by positivity
        rw [hrec k, hstep (m k) a1 a2]
        refine ⟨div_ne_zero (mul_ne_zero (by norm_num) a0) hd, ?_, ?_⟩
        · intro h
          rw [div_eq_iff hd] at h
          have h' : (m k - 1) ^ 2 = 0 := by linear_combination h
          exact a2 (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h'))
        · intro h
          rw [div_eq_iff hd] at h
          have h' : (m k + 1) ^ 2 = 0 := by linear_combination (-1 : ℝ) * h
          exact a1 (eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff two_ne_zero).1 h'))
    have hrec' : ∀ k, m (k + 1) = -2 * m k / (1 + m k ^ 2) := fun k => by
      rw [hrec k, hstep (m k) (inv k).2.1 (inv k).2.2]
    refine ⟨fun k => Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩
    · show 0 < irlsWeight ρ (-1) (m k)
      rw [hw (-1) (m k) (Ne.symm (inv k).2.1)]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm (inv k).2.1))).symm
    · show 0 < irlsWeight ρ 1 (m k)
      rw [hw 1 (m k) (Ne.symm (inv k).2.2)]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm (inv k).2.2))).symm
    · rintro ⟨L, hL⟩
      have hcont : Continuous fun t : ℝ => -2 * t / (1 + t ^ 2) :=
        Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)
      have h1 : Tendsto (fun k => m (k + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun k => m (k + 1)) atTop (𝓝 (-2 * L / (1 + L ^ 2))) := by
        refine ((hcont.tendsto L).comp hL).congr fun k => ?_
        simp only [Function.comp_apply]
        rw [hrec' k]
      have hLeq : L = -2 * L / (1 + L ^ 2) := tendsto_nhds_unique h1 h2
      have hL0 : L = 0 := by
        have hd : (1 : ℝ) + L ^ 2 ≠ 0 := by positivity
        rw [eq_div_iff hd] at hLeq
        have h3 : L * (3 + L ^ 2) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact h
        · exfalso
          nlinarith [sq_nonneg L]
      have hle1 : ∀ k, |m (k + 1)| ≤ 1 := fun k => by
        rw [hrec' k, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + m k ^ 2),
          div_le_one (by positivity), abs_mul]
        have h4 : |(-2 : ℝ)| = 2 := by norm_num
        rw [h4]
        nlinarith [sq_nonneg (|m k| - 1), sq_abs (m k)]
      have hmono : ∀ k, |m (k + 1)| ≤ |m (k + 2)| := fun k => by
        have hb := hle1 k
        have ha0 : 0 ≤ |m (k + 1)| := abs_nonneg _
        have hsq : m (k + 1) ^ 2 = |m (k + 1)| ^ 2 := (sq_abs _).symm
        rw [hrec' (k + 1), abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + m (k + 1) ^ 2),
          le_div_iff₀ (by positivity), abs_mul, hsq]
        have h4 : |(-2 : ℝ)| = 2 := by norm_num
        rw [h4]
        nlinarith [mul_nonneg (mul_nonneg ha0 (sub_nonneg.2 hb)) (by linarith : (0 : ℝ) ≤ 1 + |m (k + 1)|)]
      have hlow : ∀ j, |m 1| ≤ |m (j + 1)| := fun j => by
        induction j with
        | zero => exact le_rfl
        | succ j ih => exact ih.trans (hmono j)
      have hpos : 0 < |m 1| := abs_pos.2 (inv 1).1
      rw [hL0] at hL
      have hev := (hL.abs).eventually_lt_const (by simpa using hpos : |(0 : ℝ)| < |m 1|)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
      exact absurd (hK (K + 1) (by omega)) (not_lt.2 (hlow K))
