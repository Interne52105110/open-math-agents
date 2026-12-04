import OMAStatements.S_mo_396536
import Mathlib

/-!
Test the inequality on constant functions u = c with c > 0. The left side is c * N with
N the L^p norm of the identity under the standard Gaussian (N > 0), the right side is C * c^p.
Since p > 1 this fails for a suitable small c > 0.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_396536.main := by
  intro p hp ⟨C, hC⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpE : (p : ENNReal) ≠ 0 := by
    have : p ≠ 0 := by
      intro h
      rw [h] at hp
      exact absurd hp (not_lt.mpr zero_le_one)
    exact_mod_cast this
  have hid : MemLp (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal p
  have hN : 0 < lpNorm (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) := by
    refine lt_of_le_of_ne lpNorm_nonneg (Ne.symm ?_)
    intro h
    rw [lpNorm_eq_zero hid hpE] at h
    have h1 : gaussianReal 0 1 {x | ¬ (id x = (0 : ℝ → ℝ) x)} = 0 := ae_iff.mp h
    have h2 : {x : ℝ | ¬ (id x = (0 : ℝ → ℝ) x)} = {0}ᶜ := by
      ext x
      simp
    rw [h2] at h1
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h3 : gaussianReal 0 1 {(0 : ℝ)} = 0 := measure_singleton 0
    have h4 : gaussianReal 0 1 (({0}ᶜ : Set ℝ) ∪ {0}) = 0 := measure_union_null h1 h3
    rw [Set.compl_union_self, measure_univ] at h4
    exact one_ne_zero h4
  set N := lpNorm (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) with hNdef
  have key : ∀ c : ℝ, 0 < c → c * N ≤ C * c ^ (p : ℝ) := by
    intro c hc
    have e : (fun x : ℝ => x * c) = c • (id : ℝ → ℝ) := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul, id_eq, mul_comm]
    have h := hC (fun _ => c) contDiff_const (memLp_const c)
      (by rw [deriv_const']; exact memLp_const 0)
      (by simp only [deriv_const', sub_zero]; rw [e]; exact hid.const_smul c)
    simp only [deriv_const', sub_zero, norm_zero, Real.zero_rpow hp0, integral_zero,
      add_zero] at h
    rw [e, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc.le] at h
    have i1 : ∫ _ : ℝ, c ^ (p : ℝ) ∂gaussianReal 0 1 = c ^ (p : ℝ) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [i1] at h
    exact h
  have h1 := key 1 one_pos
  rw [Real.one_rpow, one_mul, mul_one] at h1
  have hCpos : 0 < C := lt_of_lt_of_le hN h1
  have hpos : 0 < N / (2 * C) := by positivity
  have hq : (p : ℝ) - 1 ≠ 0 := by linarith
  set c := (N / (2 * C)) ^ (1 / ((p : ℝ) - 1)) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos hpos _
  have hc1 : c ^ ((p : ℝ) - 1) = N / (2 * C) := by
    rw [hcdef, ← Real.rpow_mul hpos.le, one_div_mul_cancel hq, Real.rpow_one]
  have hcp : c ^ (p : ℝ) = N / (2 * C) * c := by
    rw [← hc1, Real.rpow_sub_one hc.ne']
    field_simp
  have hk := key c hc
  have hcC : C * (N / (2 * C)) = N / 2 := by
    rw [mul_div_assoc', mul_comm 2 C, mul_div_mul_left N 2 hCpos.ne']
  rw [hcp, ← mul_assoc, hcC] at hk
  nlinarith [mul_pos hc hN]
