import OMAStatements.S_arxiv_2012_10759
import Mathlib

/-!
Each summand is a numerator over sqrt(chord^2 + (a * vd)^2)^3, whose denominator has derivative 0
at a = 0 and value chord^3 there. So the derivative is 0 for i = 0, 1 and the sum of vd / chord^3
for i = 2. Expanding sin (t + 2x) with cos (2x) = 1 - 2 sin x ^ 2 gives the sk term plus a multiple
of the sum of sin (2 k θ_j) / sin θ_j ^ 3, which vanishes by the reflection j to n - j.
-/

open OMA.S_arxiv_2012_10759 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main := by
  intro n k t i hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hθ : ∀ j ∈ Finset.Ico 1 n, 0 < Real.sin (halfAngle n j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have hjn : (j : ℝ) < n := by exact_mod_cast hj.2
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold halfAngle
      have : (0 : ℝ) < j := by linarith
      positivity
    · unfold halfAngle
      rw [div_lt_iff₀ hn0]
      nlinarith [Real.pi_pos]
  have hD : ∀ j ∈ Finset.Ico 1 n,
      HasDerivAt (fun a : ℝ => Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
        0 0 ∧
      Real.sqrt (chord n j ^ 2 + ((0 : ℝ) * verticalDifference n k j t) ^ 2) ^ 3 = chord n j ^ 3 := by
    intro j hj
    have hc : 0 < chord n j := by
      unfold chord
      linarith [hθ j hj]
    have hval : Real.sqrt (chord n j ^ 2 + ((0 : ℝ) * verticalDifference n k j t) ^ 2) =
        chord n j := by
      rw [zero_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hc.le]
    refine ⟨?_, by rw [hval]⟩
    have h1 : HasDerivAt (fun a : ℝ => chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2)
        0 0 := by
      have := (((hasDerivAt_id' (x := (0 : ℝ))).mul_const
        (verticalDifference n k j t)).fun_pow 2).const_add (chord n j ^ 2)
      refine this.congr_deriv ?_
      simp
    have hne : chord n j ^ 2 + ((0 : ℝ) * verticalDifference n k j t) ^ 2 ≠ 0 := by
      rw [zero_mul, zero_pow two_ne_zero, add_zero]
      positivity
    have h2 := (h1.sqrt hne).fun_pow 3
    refine h2.congr_deriv ?_
    simp
  have key0 : i ≠ 2 → ∀ j ∈ Finset.Ico 1 n,
      HasDerivAt (fun a => numerator n k j t a i /
        Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3) 0 0 := by
    intro h2 j hj
    obtain ⟨hDd, hDv⟩ := hD j hj
    have hc : 0 < chord n j := by
      unfold chord
      linarith [hθ j hj]
    have hne : Real.sqrt (chord n j ^ 2 + ((0 : ℝ) * verticalDifference n k j t) ^ 2) ^ 3 ≠ 0 := by
      rw [hDv]
      positivity
    have e : ∀ a, numerator n k j t a i = numerator n k j t 0 i := by
      intro a
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
        revert i
        decide
      rcases hi with h0 | h1 | h2'
      · simp only [numerator, if_pos h0]
      · have h0 : i ≠ 0 := by
          rw [h1]
          decide
        simp only [numerator, if_neg h0, if_pos h1]
      · exact absurd h2' h2
    have hf : (fun a => numerator n k j t a i /
        Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3) =
        fun a => numerator n k j t 0 i /
          Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3 :=
      funext fun a => by rw [e a]
    rw [hf]
    refine ((hasDerivAt_const (x := (0 : ℝ)) (c := numerator n k j t 0 i)).fun_div hDd
      hne).congr_deriv ?_
    ring
  have key2 : i = 2 → ∀ j ∈ Finset.Ico 1 n,
      HasDerivAt (fun a => numerator n k j t a i /
        Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
        (verticalDifference n k j t / chord n j ^ 3) 0 := by
    intro h2 j hj
    obtain ⟨hDd, hDv⟩ := hD j hj
    have hc : 0 < chord n j := by
      unfold chord
      linarith [hθ j hj]
    have hne : Real.sqrt (chord n j ^ 2 + ((0 : ℝ) * verticalDifference n k j t) ^ 2) ^ 3 ≠ 0 := by
      rw [hDv]
      positivity
    have h20 : i ≠ 0 := by
      rw [h2]
      decide
    have h21 : i ≠ 1 := by
      rw [h2]
      decide
    have hf : (fun a => numerator n k j t a i /
        Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3) =
        fun a => a * verticalDifference n k j t /
          Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3 :=
      funext fun a => by simp only [numerator, if_neg h20, if_neg h21]
    rw [hf]
    refine (((hasDerivAt_id' (x := (0 : ℝ))).mul_const
      (verticalDifference n k j t)).fun_div hDd hne).congr_deriv ?_
    simp only [hDv]
    rw [div_eq_div_iff (pow_pos (pow_pos hc 3) 2).ne' (pow_pos hc 3).ne']
    ring
  show HasDerivAt (fun a => ∑ j ∈ Finset.Ico 1 n, numerator n k j t a i /
    Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3) _ 0
  by_cases h2 : i = 2
  · rw [if_pos h2]
    refine (HasDerivAt.fun_sum (key2 h2)).congr_deriv ?_
    have hterm : ∀ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 =
        1 / 4 * (Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3) * Real.sin t -
          Real.cos t / 8 * (Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) := by
      intro j _
      unfold verticalDifference chord delay
      have e1 : Real.sin (t + 2 * k * halfAngle n j) = Real.sin t * Real.cos (2 * k * halfAngle n j) +
          Real.cos t * Real.sin (2 * k * halfAngle n j) := Real.sin_add _ _
      have e2 : Real.cos (2 * k * halfAngle n j) = 1 - 2 * Real.sin (k * halfAngle n j) ^ 2 := by
        rw [show (2 : ℝ) * k * halfAngle n j = 2 * (k * halfAngle n j) by ring, Real.cos_two_mul,
          Real.cos_sq']
        ring
      rw [e1, e2]
      ring
    have hB : ∑ j ∈ Finset.Ico 1 n,
        Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 = 0 := by
      have hrefl := Finset.sum_Ico_reflect
        (fun j : ℕ => Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) 1
        (show n ≤ n + 1 by omega)
      rw [show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega] at hrefl
      have hneg : ∀ j ∈ Finset.Ico 1 n,
          Real.sin (2 * k * halfAngle n (n - j)) / Real.sin (halfAngle n (n - j)) ^ 3 =
            -(Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hθ' : halfAngle n (n - j) = Real.pi - halfAngle n j := by
          unfold halfAngle
          rw [Nat.cast_sub hj.2.le, mul_sub, sub_div, mul_div_assoc, div_self hn0.ne', mul_one]
        have e1 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
          rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
          exact Real.sin_nat_mul_pi _
        have hs2 : Real.sin (2 * k * (Real.pi - halfAngle n j)) =
            -Real.sin (2 * k * halfAngle n j) := by
          rw [show 2 * (k : ℝ) * (Real.pi - halfAngle n j) =
              k * (2 * Real.pi) - 2 * k * halfAngle n j by ring, Real.sin_sub, e1,
            Real.cos_nat_mul_two_pi]
          ring
        rw [hθ', Real.sin_pi_sub, hs2]
        ring
      have hS : ∑ j ∈ Finset.Ico 1 n,
          Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 =
          -∑ j ∈ Finset.Ico 1 n,
            Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 := by
        calc ∑ j ∈ Finset.Ico 1 n,
              Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3
            = ∑ j ∈ Finset.Ico 1 n,
              Real.sin (2 * k * halfAngle n (n - j)) / Real.sin (halfAngle n (n - j)) ^ 3 :=
              hrefl.symm
          _ = ∑ j ∈ Finset.Ico 1 n,
              -(Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) :=
              Finset.sum_congr rfl hneg
          _ = _ := Finset.sum_neg_distrib _
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, hB]
    unfold sk
    ring
  · rw [if_neg h2]
    exact (HasDerivAt.fun_sum (key0 h2)).congr_deriv Finset.sum_const_zero
