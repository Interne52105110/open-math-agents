import OMAStatements.S_mo_451266
import Mathlib

/-!
A negative scalar square would make the star product of a scalar shift
vanish, forcing the self-adjoint element to be zero. Apply the C-star
identity and expand the two squares to obtain the parallelogram law.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451266.main := by
  intro A _ _ _ _ _ _ V B hs hb
  have dbl (x y : A) (he : x + x = y + y) : x = y := by
    apply smul_right_injective A (show (2 : ℂ) ≠ 0 by norm_num)
    simpa only [two_smul] using he
  have sqr (a : A) (ha : a ∈ V) : a * a = (B a a : ℂ) • (1 : A) := by
    apply dbl
    rw [hb a ha a ha, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_smul, two_smul]
  have pos (a : A) (ha : a ∈ V) : 0 ≤ B a a := by
    by_contra! h
    let r := Real.sqrt (-B a a)
    let z : ℂ := (r : ℂ) * Complex.I
    have hz : star z = -z := by simp [z]
    have hzz : z * z = (B a a : ℂ) := by
      have hr : r ^ 2 = -B a a := Real.sq_sqrt (by linarith)
      unfold z
      rw [← sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr]
      simp
    have he : a + z • (1 : A) = 0 := by
      apply (CStarRing.star_mul_self_eq_zero_iff _).mp
      rw [star_add, hs a ha, star_smul, hz, star_one, add_mul, mul_add, mul_add,
        sqr a ha, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_mul_assoc,
        one_mul, smul_smul, neg_mul, hzz, neg_smul, neg_smul]
      abel
    have he' := congrArg star he
    rw [star_add, hs a ha, star_smul, hz, star_one, neg_smul, star_zero] at he'
    have hzero : a = 0 := dbl a 0 (by
      calc
        a + a = (a + z • (1 : A)) + (a + -(z • (1 : A))) := by abel
        _ = 0 + 0 := by rw [he, he'])
    have hn := sqr a ha
    rw [hzero, zero_mul] at hn
    exact (smul_ne_zero (show (B 0 0 : ℂ) ≠ 0 by
      rw [hzero] at h
      exact_mod_cast h.ne) one_ne_zero) hn.symm
  have norm (a : A) (ha : a ∈ V) : ‖a‖ ^ 2 = B a a := by
    rw [sq, ← CStarRing.norm_star_mul_self, hs a ha, sqr a ha, norm_smul,
      norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pos a ha)]
  refine ⟨sqr, fun a ha => ⟨pos a ha, norm a ha, ?_⟩, ?_⟩
  · rw [← norm a ha]
    simp
  · intro a ha b hb'
    have h₁ := V.add_mem ha hb'
    have h₂ := V.sub_mem ha hb'
    rw [norm _ h₁, norm _ h₂, norm _ ha, norm _ hb']
    apply Complex.ofReal_injective
    push_cast
    apply smul_left_injective ℂ (one_ne_zero : (1 : A) ≠ 0)
    dsimp only
    rw [add_smul, add_smul, mul_smul, mul_smul, two_smul, two_smul,
      ← sqr _ h₁, ← sqr _ h₂, ← sqr a ha, ← sqr b hb']
    noncomm_ring
