import OMAStatements.S_mo_294394
import Mathlib

/-!
Dilation `f_l x = f (l x)` (`l > 0`) divides the normalized position moment by `l` and multiplies
the normalized momentum moment by `l` (change of variables in the moments and in the Fourier
integral). Hence, with `P, M` the moments of `f` and `g` the ground energy, `l g ≤ P + l ^ 2 M`
for every `l > 0`, which gives `g ^ 2 ≤ 4 P M`. Conversely `P M ≤ (P + M) ^ 2 / 4`, so any lower
bound `b > 0` of the uncertainty values gives `√(4 b / π) ≤ g`.
-/

open MeasureTheory FourierTransform OMA.S_mo_294394 in
theorem OMA.solution : type_of% @OMA.S_mo_294394.main := by
  have Hm : ∀ (u v : SchwartzMap ℝ ℂ) (a c : ℝ), 0 < a → (∀ x, ‖u x‖ = c * ‖v (a * x)‖) →
      ∀ k, moment k u = c ^ 2 / a ^ (k + 1) * moment k v := by
    intro u v a c ha hu k
    have hpt : ∀ x : ℝ, |x| ^ k * ‖u x‖ ^ 2 =
        c ^ 2 / a ^ k * (|a * x| ^ k * ‖v (a * x)‖ ^ 2) := by
      intro x
      rw [hu, abs_mul, abs_of_pos ha, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k ha.ne')]
      ring
    calc moment k u = ∫ x : ℝ, c ^ 2 / a ^ k * (|a * x| ^ k * ‖v (a * x)‖ ^ 2) := by
          unfold OMA.S_mo_294394.moment
          congr 1
          funext x
          exact hpt x
      _ = c ^ 2 / a ^ k * ∫ x : ℝ, |a * x| ^ k * ‖v (a * x)‖ ^ 2 := integral_const_mul _ _
      _ = c ^ 2 / a ^ k * (|a⁻¹| • ∫ y : ℝ, |y| ^ k * ‖v y‖ ^ 2) :=
          congrArg (fun t => c ^ 2 / a ^ k * t)
            (Measure.integral_comp_mul_left (fun y : ℝ => |y| ^ k * ‖v y‖ ^ 2) a)
      _ = c ^ 2 / a ^ (k + 1) * moment k v := by
          unfold OMA.S_mo_294394.moment
          rw [smul_eq_mul, abs_inv, abs_of_pos ha, pow_succ]
          ring
  have Hp : ∀ (u v : SchwartzMap ℝ ℂ) (a c : ℝ), 0 < a → c ≠ 0 →
      (∀ x, ‖u x‖ = c * ‖v (a * x)‖) → a * position u = position v := by
    intro u v a c ha hc hu
    unfold OMA.S_mo_294394.position
    rw [Hm u v a c ha hu 1, Hm u v a c ha hu 0, mul_div_mul_comm]
    have e : c ^ 2 / a ^ (1 + 1) / (c ^ 2 / a ^ (0 + 1)) = a⁻¹ := by
      rw [div_eq_iff (div_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero _ ha.ne'))]
      ring
    rw [e, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have Hs : ∀ f : SchwartzMap ℝ ℂ, f ≠ 0 → ∀ l : ℝ, 0 < l → ∃ f' : SchwartzMap ℝ ℂ, f' ≠ 0 ∧
      l * position f' = position f ∧ momentum f' = l * momentum f := by
    intro f hf l hl
    let f' : SchwartzMap ℝ ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 l hl.ne')) f
    have hf' : ∀ x, f' x = f (l * x) := fun x => by
      rw [mul_comm]
      rfl
    refine ⟨f', ?_, ?_, ?_⟩
    · intro h
      apply hf
      ext y
      have h2 : f' (l⁻¹ * y) = 0 := by
        rw [h]
        rfl
      rw [hf', ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul] at h2
      exact h2
    · exact Hp f' f l 1 hl one_ne_zero (fun x => by rw [hf', one_mul])
    · have hF : ∀ ξ : ℝ, (𝓕 f) ξ = (l : ℂ) * (𝓕 f') (l * ξ) := by
        intro ξ
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq,
          Real.fourier_real_eq]
        have h1 : (∫ x : ℝ, 𝐞 (-(x * (l * ξ))) • f' x) =
            ∫ x : ℝ, (fun y : ℝ => 𝐞 (-(y * ξ)) • f y) (l * x) := by
          congr 1
          funext x
          rw [hf', show x * (l * ξ) = l * x * ξ by ring]
        rw [h1, Measure.integral_comp_mul_left (fun y : ℝ => 𝐞 (-(y * ξ)) • f y) l, abs_inv,
          abs_of_pos hl, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hl.ne', Complex.ofReal_one, one_mul]
      have := Hp (𝓕 f) (𝓕 f') l l hl hl.ne' (fun ξ => by
        rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le])
      unfold OMA.S_mo_294394.momentum
      rw [← this]
      ring
  have hmom0 : ∀ k (f : SchwartzMap ℝ ℂ), 0 ≤ moment k f := fun k f =>
    integral_nonneg (fun x => by positivity)
  have hpos0 : ∀ f, 0 ≤ position f := fun f => div_nonneg (hmom0 1 f) (hmom0 0 f)
  have hmomt0 : ∀ f, 0 ≤ momentum f := fun f =>
    mul_nonneg (by positivity) (hpos0 _)
  obtain ⟨φ, -, h₂, h₃, -, h₄⟩ := exists_contDiff_tsupport_subset (n := ⊤) (x := (0 : ℝ))
    (s := Set.univ) Filter.univ_mem
  have h₂' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := h₂.comp_left rfl
  let f0 : SchwartzMap ℝ ℂ := h₂'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp h₃)
  have hf0 : f0 ≠ 0 := by
    intro h
    have := congrArg (fun g : SchwartzMap ℝ ℂ => g 0) h
    simp [f0, h₄] at this
  have hne : {e | ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 ∧ position f + momentum f = e}.Nonempty :=
    ⟨_, f0, hf0, rfl⟩
  have hbdd : BddBelow {e | ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 ∧ position f + momentum f = e} := by
    refine ⟨0, ?_⟩
    rintro e ⟨f, -, rfl⟩
    exact add_nonneg (hpos0 f) (hmomt0 f)
  have hg0 : 0 ≤ groundEnergy := Real.sInf_nonneg (by
    rintro e ⟨f, -, rfl⟩
    exact add_nonneg (hpos0 f) (hmomt0 f))
  have hgle : ∀ f : SchwartzMap ℝ ℂ, f ≠ 0 → ∀ l : ℝ, 0 < l →
      l * groundEnergy ≤ position f + l ^ 2 * momentum f := by
    intro f hf l hl
    obtain ⟨f', hf', h1, h2⟩ := Hs f hf l hl
    have h3 : groundEnergy ≤ position f' + momentum f' := csInf_le hbdd ⟨f', hf', rfl⟩
    have h4 := mul_le_mul_of_nonneg_left h3 hl.le
    rw [mul_add, h1, h2] at h4
    nlinarith [h4]
  refine ⟨?_, ?_⟩
  · rintro u ⟨f, hf, rfl⟩
    unfold OMA.S_mo_294394.uncertainty
    have hP := hpos0 f
    have hM := hmomt0 f
    have hl := hgle f hf
    generalize groundEnergy = g at hl hg0 ⊢
    generalize position f = P at hl hP ⊢
    generalize momentum f = M at hl hM ⊢
    suffices g ^ 2 ≤ 4 * (P * M) by nlinarith [Real.pi_pos]
    rcases eq_or_lt_of_le hg0 with h | hgpos
    · rw [← h]
      nlinarith [mul_nonneg hP hM]
    rcases eq_or_lt_of_le hM with hM' | hMpos
    · exfalso
      have := hl ((P + 1) / g) (by positivity)
      rw [← hM', div_mul_cancel₀ _ hgpos.ne'] at this
      nlinarith
    · obtain ⟨t, ht, htpos⟩ : ∃ t, g = 2 * M * t ∧ 0 < t :=
        ⟨g / (2 * M), by rw [mul_div_assoc', mul_div_cancel_left₀ g (by positivity)],
          by positivity⟩
      have := hl t htpos
      rw [ht] at this ⊢
      have h1 : M * t ^ 2 ≤ P := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hMpos.le]
  · intro b hb
    rcases le_or_gt b 0 with h | hbpos
    · have : 0 ≤ Real.pi * groundEnergy ^ 2 / 4 := by positivity
      linarith
    · have hc : ∀ e ∈ {e | ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 ∧ position f + momentum f = e},
          Real.sqrt (4 * b / Real.pi) ≤ e := by
        rintro e ⟨f, hf, rfl⟩
        have hbu : b ≤ uncertainty f := hb ⟨f, hf, rfl⟩
        unfold OMA.S_mo_294394.uncertainty at hbu
        have hP := hpos0 f
        have hM := hmomt0 f
        calc Real.sqrt (4 * b / Real.pi) ≤ Real.sqrt ((position f + momentum f) ^ 2) :=
              Real.sqrt_le_sqrt (by
                rw [div_le_iff₀ Real.pi_pos]
                nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (position f - momentum f))])
          _ = position f + momentum f := Real.sqrt_sq (add_nonneg hP hM)
      have hcg : Real.sqrt (4 * b / Real.pi) ≤ groundEnergy := le_csInf hne hc
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcg 2
      rw [Real.sq_sqrt (by positivity), div_le_iff₀ Real.pi_pos] at h2
      linarith
