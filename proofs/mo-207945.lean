import OMAStatements.S_mo_207945
import Mathlib

/-!
Differentiate the scalar exponential times the identity. On any n distinct
Fourier modes the diagonal sum is n times the same positive scalar.
-/

open OMA.S_mo_207945 in
theorem OMA.solution : type_of% @OMA.S_mo_207945.main := by
  intro a ha
  refine ⟨contDiff_const, ?_, by simp [evolution], ?_, ?_⟩
  · intro t
    refine ⟨⟨?_, ?_⟩, hasDerivAt_const _ _⟩
    · intro x y
      change inner ℂ (a • x) y = inner ℂ x (a • y)
      rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul]
    · intro x hx
      change 0 < (inner ℂ x (a • x)).re
      rw [inner_smul_right_eq_smul, Complex.smul_re, smul_eq_mul]
      exact mul_pos ha ((re_inner_self_pos (𝕜 := ℂ)).mpr hx)
  · intro t
    have hd := (((hasDerivAt_id' t).const_mul (-a)).exp).smul_const
      (ContinuousLinearMap.id ℂ CircleL2)
    have hder : -((generator a t).comp (evolution a t)) =
        (Real.exp (-a * t) * (-a * 1)) • ContinuousLinearMap.id ℂ CircleL2 := by
      ext x
      simp [generator, evolution, smul_smul, mul_comm]
    rw [hder]
    exact hd
  · rintro t _ ⟨C, hC⟩
    let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.exp (-a * t))
    let g : Fin n → ℤ := fun i => i.val
    have hg : Function.Injective g := by
      intro i j hij
      apply Fin.ext
      exact Int.ofNat_injective hij
    have he := (orthonormal_fourier (T := 1)).comp g hg
    have hb := hC n _ _ he he
    apply (not_le.mpr ((div_lt_iff₀ (Real.exp_pos (-a * t))).mp hn))
    refine le_trans (le_of_eq ?_) hb
    let e : Fin n → CircleL2 := (fourierLp (T := 1) 2) ∘ g
    change (n : ℝ) * _ = ∑ i, ‖inner ℂ (e i) (Real.exp (-a * t) • e i)‖
    have hnrm (i : Fin n) : ‖e i‖ = 1 := he.1 i
    simp only [inner_smul_right_eq_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), inner_self_eq_norm_sq_to_K, hnrm]
    simp
