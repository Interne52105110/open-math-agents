import OMAStatements.S_mo_426112
import Mathlib

/-!
Leibniz's rule bounds the product by summing the binomial coefficients.
Each differentiation of the Fourier kernel contributes a factor of norm |ξ|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_426112.main := by
  intro K m C B T f _ hB hf hs hb ht
  have bound : ∀ (φ : ℝ → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k φ x‖ ≤ M) →
      ‖T (fun x => f x * φ x)‖ ≤ (C * 2 ^ m * B) * M := by
    intro φ M hM hφ hφb
    rw [mul_assoc, mul_assoc]
    refine ht (f * φ) _ (by positivity) (hf.mul hφ) ?_ ?_
    · intro x hx
      simp [hs x hx]
    intro k hk x hx
    rw [iteratedDeriv_mul (contDiff_infty.mp hf k).contDiffAt
      (contDiff_infty.mp hφ k).contDiffAt]
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B * M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (hb i (by have := Finset.mem_range.mp hi; omega) x hx) (by positivity))
          (hφb _ ((Nat.sub_le k i).trans hk) x hx) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ k * B * M := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        simp
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        norm_num
  refine ⟨?_, bound, ?_⟩
  · intro φ hφ
    have hz : (fun x => f x * φ x) = 0 := by
      funext x
      by_cases hx : x ∈ K
      · simp [hφ x hx]
      · simp [hs x hx]
    rw [hz, map_zero]
  intro ξ
  let g := fun x : ℝ => Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ)))
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  refine bound g _ (by positivity) (contDiff_const.mul (hr.mul contDiff_const)).cexp ?_
  have hd : deriv g = fun x => g x * (-Complex.I * ξ) := by
    funext x
    simpa [g] using ((((hasDerivAt_id' x).ofReal_comp.mul_const (ξ : ℂ)).const_mul
      (-Complex.I)).cexp.deriv)
  have hn (k : ℕ) (x : ℝ) : ‖iteratedDeriv k g x‖ = |ξ| ^ k := by
    induction k with
    | zero => simp [g, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    | succ k ih =>
      rw [iteratedDeriv_succ', hd, iteratedDeriv_mul_const_field, norm_mul, ih, pow_succ]
      simp
  intro k hk x _
  rw [hn]
  exact (pow_le_pow_left₀ (abs_nonneg ξ) (by linarith : |ξ| ≤ 1 + |ξ|) k).trans
    (pow_le_pow_right₀ (by simp) hk)
