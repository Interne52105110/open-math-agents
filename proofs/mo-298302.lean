import OMAStatements.S_mo_298302
import Mathlib

/-!
Work with `T t = ∑' i, ENNReal.ofReal (‖t (b i)‖ ^ 2)` in the extended nonnegative reals.
Parseval and the exchange of a double sum give `T t = T (adjoint t)`; termwise
`T (a * s) ≤ ‖a‖ ^ 2 * T s`.  Hence `T (a * t * c) ≤ ‖a‖ ^ 2 * ‖adjoint c‖ ^ 2 * T t`.
For the second part, the rank-one operators `x ↦ ⟪v, x⟫ • w` are Hilbert-Schmidt, and commuting
with them forces `⟪x, x⟫ • a w = ⟪x, a x⟫ • w`, so `a` is a scalar.
-/

theorem OMA.solution : type_of% @OMA.S_mo_298302.main := by
  intro ι H _ _ _ b a
  have PR : ∀ x : H, HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
    intro x
    have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
    have e1 : (fun i => Complex.reCLM (inner ℂ x (b i) * inner ℂ (b i) x)) =
        fun i => ‖inner ℂ (b i) x‖ ^ 2 := by
      funext i
      refine (inner_mul_symm_re_eq_norm (𝕜 := ℂ) x (b i)).trans ?_
      rw [norm_mul, norm_inner_symm x (b i), sq]
    have e2 : Complex.reCLM (inner ℂ x x) = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [e1, e2] at h
    exact h
  have P : ∀ x : H, ENNReal.ofReal (‖x‖ ^ 2) = ∑' j, ENNReal.ofReal (‖inner ℂ (b j) x‖ ^ 2) := by
    intro x
    rw [← (PR x).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (PR x).summable]
  have K : ∀ t : H →L[ℂ] H, ∑' i, ENNReal.ofReal (‖t (b i)‖ ^ 2) =
      ∑' i, ENNReal.ofReal (‖ContinuousLinearMap.adjoint t (b i)‖ ^ 2) := by
    intro t
    calc ∑' i, ENNReal.ofReal (‖t (b i)‖ ^ 2)
        = ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (b j) (t (b i))‖ ^ 2) :=
          tsum_congr (fun i => P _)
      _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (b j) (t (b i))‖ ^ 2) := ENNReal.tsum_comm
      _ = ∑' j, ∑' i, ENNReal.ofReal
            (‖inner ℂ (b i) (ContinuousLinearMap.adjoint t (b j))‖ ^ 2) :=
          tsum_congr (fun j => tsum_congr (fun i => by
            rw [← ContinuousLinearMap.adjoint_inner_left t (b i) (b j), norm_inner_symm]))
      _ = ∑' i, ENNReal.ofReal (‖ContinuousLinearMap.adjoint t (b i)‖ ^ 2) :=
          tsum_congr (fun j => (P _).symm)
  have L : ∀ a s : H →L[ℂ] H, ∑' i, ENNReal.ofReal (‖(a * s) (b i)‖ ^ 2) ≤
      ENNReal.ofReal (‖a‖ ^ 2) * ∑' i, ENNReal.ofReal (‖s (b i)‖ ^ 2) := by
    intro a s
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm (s (b i))) 2)
  have hiff1 : ∀ t : H →L[ℂ] H, OMA.S_mo_298302.IsHS b t →
      ∑' i, ENNReal.ofReal (‖t (b i)‖ ^ 2) ≠ ⊤ := by
    intro t ht
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ht]
    exact ENNReal.ofReal_ne_top
  have hiff2 : ∀ t : H →L[ℂ] H, ∑' i, ENNReal.ofReal (‖t (b i)‖ ^ 2) ≠ ⊤ →
      OMA.S_mo_298302.IsHS b t := by
    intro t ht
    have h := ENNReal.summable_toReal ht
    have e : (fun i => (ENNReal.ofReal (‖t (b i)‖ ^ 2)).toReal) = fun i => ‖t (b i)‖ ^ 2 := by
      funext i
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    rw [e] at h
    exact h
  refine ⟨?_, ?_⟩
  · intro t ht
    apply hiff2
    have h1 := L (a : H →L[ℂ] H) (t * ((a⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H))
    have hadj : ContinuousLinearMap.adjoint (t * ((a⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) =
        ContinuousLinearMap.adjoint ((a⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) *
          ContinuousLinearMap.adjoint t :=
      ContinuousLinearMap.adjoint_comp t _
    have h2 := L (ContinuousLinearMap.adjoint ((a⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H))
      (ContinuousLinearMap.adjoint t)
    rw [← hadj, ← K, ← K] at h2
    rw [mul_assoc]
    refine ne_top_of_le_ne_top ?_ (h1.trans (mul_le_mul_right h2 _))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hiff1 t ht))
  · intro hcomm
    have hrank : ∀ v w x : H, inner ℂ v x • (a : H →L[ℂ] H) w =
        inner ℂ v ((a : H →L[ℂ] H) x) • w := by
      intro v w x
      have hHS : OMA.S_mo_298302.IsHS b ((innerSL ℂ v).smulRight w) := by
        have hs := (PR v).summable.mul_right (‖w‖ ^ 2)
        have e : (fun i => ‖((innerSL ℂ v).smulRight w) (b i)‖ ^ 2) =
            fun i => ‖inner ℂ (b i) v‖ ^ 2 * ‖w‖ ^ 2 := by
          funext i
          change ‖inner ℂ v (b i) • w‖ ^ 2 = _
          rw [norm_smul, mul_pow, norm_inner_symm]
        unfold OMA.S_mo_298302.IsHS
        rw [e]
        exact hs
      have h := DFunLike.congr_fun (hcomm _ hHS) x
      change (a : H →L[ℂ] H) (inner ℂ v x • w) = inner ℂ v ((a : H →L[ℂ] H) x) • w at h
      rw [map_smul] at h
      exact h
    by_cases hH : ∃ x : H, x ≠ 0
    · obtain ⟨x, hx⟩ := hH
      refine ⟨inner ℂ x ((a : H →L[ℂ] H) x) / inner ℂ x x, ?_⟩
      apply ContinuousLinearMap.ext
      intro w
      change (a : H →L[ℂ] H) w = (inner ℂ x ((a : H →L[ℂ] H) x) / inner ℂ x x) • w
      rw [div_eq_inv_mul, mul_smul, ← hrank x w x, smul_smul,
        inv_mul_cancel₀ (inner_self_ne_zero.mpr hx), one_smul]
    · refine ⟨0, ?_⟩
      apply ContinuousLinearMap.ext
      intro w
      have hw : w = 0 := by
        by_contra h
        exact hH ⟨w, h⟩
      rw [hw]
      simp
