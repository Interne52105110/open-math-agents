import OMAStatements.S_mo_476798
import Mathlib

/-!
Part 1 is immediate: the real part of the shifted form is the old real part plus lam * weakSq u.
Part 2 uses D = - (inner product). Then D u u = -‖u‖^2, so ‖D u u‖ = ‖u‖^2. On the unit
vector e_n = single n 1 we have weakSq e_n = 1/(n+1)^2, which kills any coercivity estimate
(lam ≤ n gives -1 ≥ C - 1), and with t = (n+1)^2 the shifted diagonal vanishes on e_n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476798.main := by
  refine ⟨fun D C lam h u => ?_, ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re]
    linarith [h u]
  · have hD : ∀ u : OMA.S_mo_476798.H,
        (-innerSL ℂ : OMA.S_mo_476798.H →L⋆[ℂ] OMA.S_mo_476798.H →L[ℂ] ℂ) u u
          = -((‖u‖ : ℂ) ^ 2) := by
      intro u
      rw [neg_apply, neg_apply, innerSL_apply_apply, inner_self_eq_norm_sq_to_K]
      rfl
    have hnorm : ∀ n : ℕ, ‖(lp.single 2 n (1 : ℂ) : OMA.S_mo_476798.H)‖ = 1 := by
      intro n
      rw [lp.norm_single (by norm_num), norm_one]
    have hweak : ∀ n : ℕ,
        OMA.S_mo_476798.weakSq (lp.single 2 n (1 : ℂ)) = 1 / ((n : ℝ) + 1) ^ 2 := by
      intro n
      unfold OMA.S_mo_476798.weakSq
      rw [tsum_eq_single n (fun m hm => by
        show ‖(Pi.single n (1 : ℂ) : ℕ → ℂ) m‖ ^ 2 / ((m : ℝ) + 1) ^ 2 = 0
        rw [Pi.single_eq_of_ne hm]
        simp)]
      show ‖(Pi.single n (1 : ℂ) : ℕ → ℂ) n‖ ^ 2 / ((n : ℝ) + 1) ^ 2 = _
      rw [Pi.single_eq_same]
      norm_num
    have hre : ∀ n : ℕ,
        ((-innerSL ℂ : OMA.S_mo_476798.H →L⋆[ℂ] OMA.S_mo_476798.H →L[ℂ] ℂ)
          (lp.single 2 n (1 : ℂ)) (lp.single 2 n (1 : ℂ))).re = -1 := by
      intro n
      rw [hD, hnorm]
      simp
    refine ⟨-innerSL ℂ, ?_, ?_, ?_⟩
    · intro u
      apply le_of_eq
      rw [hD, norm_neg, norm_pow, Complex.norm_real, norm_norm]
    · rintro ⟨C, hC, lam, hl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge lam
      have h1 := hl (lp.single 2 n (1 : ℂ))
      rw [hre, hnorm, hweak] at h1
      have hq : lam * (1 / ((n : ℝ) + 1) ^ 2) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        nlinarith [sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
    · intro R
      obtain ⟨n, hn⟩ := exists_nat_ge R
      refine ⟨((n : ℝ) + 1) ^ 2,
        by nlinarith [sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by positivity,
        lp.single 2 n (1 : ℂ), hnorm n, ?_⟩
      rw [hD, hnorm, hweak, mul_one_div_cancel (by positivity)]
      simp
