import OMAStatements.S_mo_226845
import Mathlib

/-!
Use Cauchy-Schwarz, evaluate the logarithmic integral at an exponential cutoff, and compare the series with the harmonic series.
-/

open OMA.S_mo_226845 in
theorem OMA.solution : type_of% @OMA.S_mo_226845.main := by
  constructor
  · intro l c S hl
    have h := Finset.sum_mul_sq_le_sq_mul_sq S c (fun k => Real.sqrt (1 + l k) * c k)
    have h1 (k : ℕ) : c k * (Real.sqrt (1 + l k) * c k) = Real.sqrt (1 + l k) * c k ^ 2 := by ring
    have h2 (k : ℕ) : (Real.sqrt (1 + l k) * c k) ^ 2 = (1 + l k) * c k ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [hl k])]
    simpa only [h1, h2] using h
  have formula (ε : ℝ) (he : 0 < ε) : (∫ x in ε..1, (1 : ℝ) ^ 2 / x) = -Real.log ε := by
    rw [one_pow, integral_one_div_of_pos he one_pos, one_div, Real.log_inv]
  refine ⟨⟨fun ε he _ => formula ε he, ?_⟩, ?_⟩
  · intro M
    have ht := Real.exp_pos (-|M| - 1)
    refine ⟨_, ht, Real.exp_lt_one_iff.mpr (by linarith [abs_nonneg M]), ?_⟩
    rw [formula _ ht, Real.log_exp]
    linarith [le_abs_self M]
  · intro h
    apply Real.not_summable_one_div_natCast
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ h
    intro m
    push_cast
    by_cases hm : m = 0
    · subst m
      simp
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
