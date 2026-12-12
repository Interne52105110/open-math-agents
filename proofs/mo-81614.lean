import OMAStatements.S_mo_81614
import Mathlib

/-!
All identities in `ℚ × ℚ` are transported to `ℂ` through the injective map
`φ (a, b) = a + b ω` with `ω = (-1 + i √3) / 2`, which turns `cMul`, `cAdd`, `cSub` into the
field operations; there they follow from `ω² + ω + 1 = 0`. Finite facts about the character
`char3` and the action on the basis `δ_i` are checked by `decide`.
Irreducibility: shift a nonzero vector, average over `τ` to get `δ₀`, then shift with `σ`.
Schur: `T δ₀` is `τ`-fixed hence a multiple of `δ₀`, and `σ` carries this to `δ₁, δ₂`.
Hesse pencil: evaluate the invariance identities at a few points to kill the other coefficients.
Singularity: multiply the three equations; conversely exhibit points for `λ = 1, ω, ω²`.
-/

open OMA.S_mo_81614 in
theorem OMA.solution : type_of% @OMA.S_mo_81614.main := by
  -- finite facts
  have hca : ∀ l x y : Fin 3, char3 l (x + y) = cMul (char3 l x) (char3 l y) := by decide +kernel
  have hcb : ∀ l l' x : Fin 3, char3 (l + l') x = cMul (char3 l x) (char3 l' x) := by decide +kernel
  have hχ0 : ∀ l : Fin 3, char3 l 0 = cOne := by decide +kernel
  have hχ0' : ∀ x : Fin 3, char3 0 x = cOne := by decide +kernel
  have hχn1 : ∀ l t : Fin 3, cMul (char3 l t) (char3 (-l) t) = cOne := by decide +kernel
  have hχn2 : ∀ l t : Fin 3, cMul (char3 l t) (char3 l (-t)) = cOne := by decide +kernel
  have hl1 : ∀ l : Fin 3, char3 l 1 = cOne → l = 0 := by decide +kernel
  have ht1 : ∀ t : Fin 3, char3 1 t = cOne → t = 0 := by decide +kernel
  have hχnz : ∀ x : Fin 3, x ≠ 0 →
      cAdd (cAdd cOne (char3 1 x)) (cMul (char3 1 x) (char3 1 x)) = cZero := by decide +kernel
  have hχne1 : ∀ x : Fin 3, x ≠ 0 → char3 1 x ≠ cOne := by decide +kernel
  have hτ0 : schrodAct h3Tau (delta3 0) = delta3 0 := by decide +kernel
  have hσ0 : schrodAct h3Sigma (delta3 0) = delta3 2 := by decide +kernel
  have hσ2 : schrodAct h3Sigma (delta3 2) = delta3 1 := by decide +kernel
  have hshift : ∀ i : Fin 3, schrodAct (cOne, -i, 0) (delta3 0) = delta3 i := by decide +kernel
  have hd00 : delta3 0 0 = cOne := by decide +kernel
  have hd0x : ∀ x : Fin 3, x ≠ 0 → delta3 0 x = cZero := by decide +kernel
  have hx3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide +kernel
  -- the embedding into ℂ
  let ω : ℂ := ⟨-1 / 2, √3 / 2⟩
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    apply Complex.ext
    · simp only [ω, pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      linear_combination (-1 / 4 : ℝ) * h3
    · simp only [ω, pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have hw1 : ω - 1 ≠ 0 := by
    intro h
    have h' : ω = 1 := by linear_combination h
    rw [h'] at hω
    norm_num at hω
  have hw2 : ω ^ 2 - 1 ≠ 0 := by
    intro h
    have h' : ω = -2 := by linear_combination hω - h
    rw [h'] at h
    norm_num at h
  let φ : ℚ × ℚ → ℂ := fun x => (x.1 : ℂ) + (x.2 : ℂ) * ω
  have hinj : ∀ x y : ℚ × ℚ, φ x = φ y → x = y := by
    intro x y h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [φ, ω, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ratCast_re, Complex.ratCast_im] at hre him
    have h2 : (x.2 : ℝ) = y.2 := by
      have : ((x.2 : ℝ) - y.2) * √3 = 0 := by linear_combination 2 * him
      rcases mul_eq_zero.mp this with h | h
      · linear_combination h
      · exact absurd h hs3.ne'
    have h1 : (x.1 : ℝ) = y.1 := by linear_combination hre + (1 / 2 : ℝ) * h2
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hm : ∀ x y, φ (cMul x y) = φ x * φ y := by
    intro x y
    simp only [φ, cMul]
    push_cast
    linear_combination (-((x.2 : ℂ) * y.2)) * hω
  have ha : ∀ x y, φ (cAdd x y) = φ x + φ y := by
    intro x y
    simp only [φ, cAdd]
    push_cast
    ring
  have hs : ∀ x y, φ (cSub x y) = φ x - φ y := by
    intro x y
    simp only [φ, cSub]
    push_cast
    ring
  have h0 : φ cZero = 0 := by simp [φ, cZero]
  have h1 : φ cOne = 1 := by simp [φ, cOne]
  have hwφ : φ cOmega = ω := by simp [φ, cOmega]
  have hm1 : φ (-1, 0) = -1 := by simp [φ]
  have h3φ : φ (3, 0) = 3 := by simp [φ]
  have hcube : ∀ x, φ (cCube x) = φ x ^ 3 := by
    intro x
    simp only [cCube, hm]
    ring
  have hne : ∀ x, x ≠ cZero ↔ φ x ≠ 0 :=
    fun x => ⟨fun h h' => h (hinj _ _ (h'.trans h0.symm)), fun h h' => h (h' ▸ h0)⟩
  have hφinv : ∀ x, x ≠ cZero → φ (cInv x) * φ x = 1 := by
    rintro ⟨a, b⟩ hx
    have hN : a ^ 2 - a * b + b ^ 2 ≠ 0 := by
      intro h
      apply hx
      have ha2 : a ^ 2 = 0 := by nlinarith [sq_nonneg (2 * b - a), sq_nonneg a]
      have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
      rw [(pow_eq_zero_iff two_ne_zero).mp ha2, (pow_eq_zero_iff two_ne_zero).mp hb2]
      rfl
    have e : cMul (cInv (a, b)) (a, b) = cOne := by
      simp only [cMul, cInv, cNorm, cOne, Prod.mk.injEq]
      constructor
      · linear_combination mul_inv_cancel₀ hN
      · ring
    rw [← hm, e, h1]
  -- decomposition of vectors
  have hdec : ∀ v : Fin 3 → ℚ × ℚ, v = vAdd (vSmul (v 0) (delta3 0))
      (vAdd (vSmul (v 1) (delta3 1)) (vSmul (v 2) (delta3 2))) := by
    intro v
    funext x
    apply hinj
    simp only [vAdd, vSmul, ha, hm]
    rcases hx3 x with rfl | rfl | rfl <;> simp [delta3, h0, h1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- associativity
    intro g₁ g₂ g₃
    simp only [h3Mul, hca, hcb]
    refine Prod.ext (hinj _ _ ?_) (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))
    simp only [hm]
    ring
  · intro g
    constructor
    · simp only [h3Mul, h3One, hχ0]
      refine Prod.ext (hinj _ _ ?_) (Prod.ext (zero_add _) (zero_add _))
      simp only [hm, h1]
      ring
    · simp only [h3Mul, h3One, hχ0']
      refine Prod.ext (hinj _ _ ?_) (Prod.ext (add_zero _) (add_zero _))
      simp only [hm, h1]
      ring
  · intro g hg
    have hi := hφinv _ hg
    constructor
    · simp only [h3Mul, h3Inv, h3One]
      refine Prod.ext (hinj _ _ ?_) (Prod.ext (add_neg_cancel _) (add_neg_cancel _))
      have hc := congrArg φ (hχn1 g.2.2 g.2.1)
      simp only [hm, h1] at hc ⊢
      linear_combination (φ (char3 g.2.2 g.2.1) * φ (char3 (-g.2.2) g.2.1)) * hi + hc
    · simp only [h3Mul, h3Inv, h3One]
      refine Prod.ext (hinj _ _ ?_) (Prod.ext (neg_add_cancel _) (neg_add_cancel _))
      have hc := congrArg φ (hχn2 g.2.2 g.2.1)
      simp only [hm, h1] at hc ⊢
      linear_combination (φ (char3 g.2.2 g.2.1) * φ (char3 g.2.2 (-g.2.1))) * hi + hc
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rintro ⟨k, t, l⟩ hg
    have hk : φ k ≠ 0 := (hne k).mp hg
    constructor
    · intro H
      have hσ := H h3Sigma (by decide +kernel)
      have hτ := H h3Tau (by decide +kernel)
      simp only [h3Mul, h3Sigma, h3Tau, Prod.mk.injEq] at hσ hτ
      have e1 := congrArg φ hσ.1
      have e2 := congrArg φ hτ.1
      simp only [hm, h1, hχ0, hχ0'] at e1 e2
      have f1 : φ (char3 l 1) = 1 := mul_left_cancel₀ hk (by linear_combination -e1)
      have f2 : φ (char3 1 t) = 1 := mul_left_cancel₀ hk (by linear_combination e2)
      exact ⟨ht1 t (hinj _ _ (f2.trans h1.symm)), hl1 l (hinj _ _ (f1.trans h1.symm))⟩
    · rintro ⟨rfl, rfl⟩ h _
      simp only [h3Mul, hχ0, hχ0']
      refine Prod.ext (hinj _ _ ?_) (Prod.ext (add_comm _ _) (add_comm _ _))
      simp only [hm]
      ring
  · -- representation
    intro g₁ g₂ f
    funext x
    simp only [schrodAct, h3Mul, hca, hcb]
    rw [show g₁.2.1 + g₂.2.1 + x = g₂.2.1 + (g₁.2.1 + x) by abel]
    apply hinj
    simp only [hm]
    ring
  · intro f
    funext x
    simp only [schrodAct, h3One, hχ0', zero_add]
    apply hinj
    simp only [hm, h1]
    ring
  · intro g c f₁ f₂
    funext x
    apply hinj
    simp only [schrodAct, vAdd, vSmul, ha, hm]
    ring
  · -- irreducibility
    rintro W hadd hsmul hact ⟨f, hf, x0, hx0⟩ v
    have hf1 : W (schrodAct (cOne, x0, 0) f) := hact _ _ hf
    have hf10 : schrodAct (cOne, x0, 0) f 0 = f x0 := by
      simp only [schrodAct, hχ0', add_zero]
      apply hinj
      simp only [hm, h1]
      ring
    generalize schrodAct (cOne, x0, 0) f = f1 at hf1 hf10
    have hP : W (vAdd (vAdd f1 (schrodAct h3Tau f1)) (schrodAct h3Tau (schrodAct h3Tau f1))) :=
      hadd _ _ (hadd _ _ hf1 (hact _ _ hf1)) (hact _ _ (hact _ _ hf1))
    have hPv : vAdd (vAdd f1 (schrodAct h3Tau f1)) (schrodAct h3Tau (schrodAct h3Tau f1)) =
        vSmul (cMul (3, 0) (f1 0)) (delta3 0) := by
      funext x
      simp only [vAdd, vSmul, schrodAct, h3Tau, zero_add]
      by_cases hx : x = 0
      · subst hx
        rw [hχ0, hd00]
        apply hinj
        simp only [ha, hm, h1, h3φ]
        ring
      · have hz := congrArg φ (hχnz x hx)
        simp only [ha, hm, h1, h0] at hz
        rw [hd0x x hx]
        apply hinj
        simp only [ha, hm, h1, h0]
        linear_combination (φ (f1 x)) * hz
    have ha3 : cMul (3, 0) (f1 0) ≠ cZero := by
      rw [hne, hm, h3φ, hf10]
      exact mul_ne_zero three_ne_zero ((hne _).mp hx0)
    have hd0 : W (delta3 0) := by
      have := hsmul (cInv (cMul (3, 0) (f1 0))) _ hP
      rw [hPv] at this
      convert this using 1
      funext x
      apply hinj
      have hi := hφinv _ ha3
      simp only [hm] at hi
      simp only [vSmul, hm]
      linear_combination (-(φ (delta3 0 x))) * hi
    have hdel : ∀ i, W (delta3 i) := by
      intro i
      rw [← hshift i]
      exact hact _ _ hd0
    rw [hdec v]
    exact hadd _ _ (hsmul _ _ (hdel 0)) (hadd _ _ (hsmul _ _ (hdel 1)) (hsmul _ _ (hdel 2)))
  · -- Schur
    intro T hTadd hTsmul hTσ hTτ
    have hvs : ∀ g c f, schrodAct g (vSmul c f) = vSmul c (schrodAct g f) := by
      intro g c f
      funext x
      apply hinj
      simp only [schrodAct, vSmul, hm]
      ring
    have hT0 : T (delta3 0) = vSmul (T (delta3 0) 0) (delta3 0) := by
      have hu : schrodAct h3Tau (T (delta3 0)) = T (delta3 0) := by rw [← hTτ, hτ0]
      funext x
      have hux := congrFun hu x
      simp only [schrodAct, h3Tau, zero_add] at hux
      by_cases hx : x = 0
      · subst hx
        apply hinj
        simp only [vSmul, hd00, hm, h1]
        ring
      · have hc1' : φ (char3 1 x) ≠ 1 := fun h => hχne1 x hx (hinj _ _ (h.trans h1.symm))
        apply hinj
        simp only [vSmul, hd0x x hx, hm, h0, mul_zero]
        have hux' := congrArg φ hux
        simp only [hm, h1, one_mul] at hux'
        have : (φ (char3 1 x) - 1) * φ (T (delta3 0) x) = 0 := by linear_combination hux'
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sub_eq_zero.mp h) hc1'
        · exact h
    refine ⟨T (delta3 0) 0, ?_⟩
    generalize T (delta3 0) 0 = c at hT0 ⊢
    have hT2 : T (delta3 2) = vSmul c (delta3 2) := by rw [← hσ0, hTσ, hT0, hvs]
    have hT1 : T (delta3 1) = vSmul c (delta3 1) := by rw [← hσ2, hTσ, hT2, hvs]
    intro f
    rw [hdec f, hTadd, hTadd, hTsmul, hTsmul, hTsmul, hT0, hT1, hT2]
    funext x
    apply hinj
    simp only [vAdd, vSmul, ha, hm]
    ring
  · -- Hesse pencil invariance
    intro a b x y z
    constructor
    · apply hinj
      simp only [hesseCubic, ha, hm, hcube]
      ring
    · apply hinj
      simp only [hesseCubic, ha, hm, hcube, hwφ]
      linear_combination (φ a * (ω - 1) * φ y ^ 3 + φ a * (ω ^ 3 + 1) * (ω - 1) * φ z ^ 3 +
        φ b * (ω - 1) * φ x * φ y * φ z) * hω
  · -- classification
    intro c hcyc hτ
    have eA := congrArg φ (hτ cOne cOne cZero)
    have eB := congrArg φ (hτ cOne (-1, 0) cZero)
    have eC := congrArg φ (hτ cOne cZero cOne)
    have eD := congrArg φ (hτ cOne cZero (-1, 0))
    have eE := congrArg φ (hτ cZero cOne cOne)
    have eF := congrArg φ (hτ cZero cOne (-1, 0))
    have eG := congrArg φ (hcyc cOne cZero cZero)
    have eH := congrArg φ (hcyc cZero cOne cZero)
    simp only [evalCubic, ha, hm, hcube, h0, h1, hwφ, hm1] at eA eB eC eD eE eF eG eH
    have z1 : ∀ u v : ℂ, u * v = 0 → v ≠ 0 → u = 0 := fun u v h hv =>
      (mul_eq_zero.mp h).resolve_right hv
    have k3 : φ (c 3) = 0 := z1 _ _ (by
      linear_combination (1 / 2 : ℂ) * eA - (1 / 2 : ℂ) * eB - φ (c 1) * (ω - 1) * hω) hw1
    have k4 : φ (c 4) = 0 := z1 _ _ (by
      linear_combination (1 / 2 : ℂ) * eA + (1 / 2 : ℂ) * eB) hw2
    have k7 : φ (c 7) = 0 := z1 _ _ (by
      linear_combination (1 / 2 : ℂ) * eC + (1 / 2 : ℂ) * eD - φ (c 7) * ω * (ω - 1) * hω) hw1
    have k8 : φ (c 8) = 0 := z1 _ _ (by
      linear_combination (1 / 2 : ℂ) * eC - (1 / 2 : ℂ) * eD
        - φ (c 2) * (ω - 1) * (ω ^ 3 + 1) * hω) hw2
    have k6 : φ (c 6) = 0 := z1 _ _ (by
      linear_combination (1 / 2 : ℂ) * eE + (1 / 2 : ℂ) * eF
        - (φ (c 1) + φ (c 6) * ω ^ 2) * (ω - 1) * hω) hw2
    have k5 : φ (c 5) = 0 := z1 _ _ (by
      linear_combination (1 / 2 : ℂ) * eE - (1 / 2 : ℂ) * eF
        - φ (c 2) * (ω - 1) * (ω ^ 3 + 1) * hω - φ (c 5) * ω * (ω - 1) * hω) hw1
    have k1 : φ (c 1) = φ (c 0) := by linear_combination eG
    have k2 : φ (c 2) = φ (c 0) := by linear_combination eH + eG
    refine ⟨c 0, c 9, fun x y z => hinj _ _ ?_⟩
    simp only [evalCubic, hesseCubic, ha, hm, hcube]
    rw [k1, k2, k3, k4, k5, k6, k7, k8]
    ring
  · -- singular points
    intro lam
    constructor
    · rintro ⟨x, y, z, hnz, e1, e2, e3⟩
      have f1 := congrArg φ e1
      have f2 := congrArg φ e2
      have f3 := congrArg φ e3
      simp only [hs, hm, h0] at f1 f2 f3
      have hnz' : φ x ≠ 0 ∨ φ y ≠ 0 ∨ φ z ≠ 0 :=
        hnz.imp (hne _).mp (Or.imp (hne _).mp (hne _).mp)
      apply hinj
      rw [hcube, h1]
      generalize φ x = X at f1 f2 f3 hnz'
      generalize φ y = Y at f1 f2 f3 hnz'
      generalize φ z = Z at f1 f2 f3 hnz'
      generalize φ lam = L at f1 f2 f3
      have hX : X ≠ 0 := by
        intro h
        have hY : Y = 0 := mul_self_eq_zero.mp (by linear_combination f2 + L * Z * h)
        have hZ : Z = 0 := mul_self_eq_zero.mp (by linear_combination f3 + L * Y * h)
        rcases hnz' with h' | h' | h' <;> contradiction
      have hY : Y ≠ 0 := by
        intro h
        have hZ : Z = 0 := mul_self_eq_zero.mp (by linear_combination f3 + L * X * h)
        exact absurd (mul_self_eq_zero.mp (by linear_combination f1 + L * Z * h)) hX
      have hZ : Z ≠ 0 := by
        intro h
        exact absurd (mul_self_eq_zero.mp (by linear_combination f1 + L * Y * h)) hX
      have : (X * Y * Z) ^ 2 * (L ^ 3 - 1) = 0 := by
        linear_combination (-(Y ^ 2 * Z ^ 2)) * f1 - (L * Y * Z ^ 3) * f2
          - (L ^ 2 * X * Y * Z ^ 2) * f3
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hX hY) hZ))
      · linear_combination h
    · intro hL
      have hL' : φ lam ^ 3 = 1 := by rw [← hcube, hL, h1]
      have hfac : (φ lam - 1) * ((φ lam - ω) * (φ lam + ω + 1)) = 0 := by
        linear_combination hL' - (φ lam - 1) * hω
      rcases mul_eq_zero.mp hfac with h | h
      · have hl : φ lam = 1 := by linear_combination h
        refine ⟨cOne, cOne, cOne, Or.inl (by decide +kernel), ?_, ?_, ?_⟩ <;> apply hinj <;>
          simp only [hs, hm, h1, h0, hl] <;> ring
      rcases mul_eq_zero.mp h with h | h
      · have hl : φ lam = ω := by linear_combination h
        refine ⟨cOne, cOne, cMul cOmega cOmega, Or.inl (by decide +kernel), ?_, ?_, ?_⟩ <;> apply hinj <;>
          simp only [hs, hm, h1, h0, hl, hwφ]
        · linear_combination (1 - ω) * hω
        · linear_combination (1 - ω) * hω
        · linear_combination ω * (ω - 1) * hω
      · have hl : φ lam = -ω - 1 := by linear_combination h
        refine ⟨cOne, cOne, cOmega, Or.inl (by decide +kernel), ?_, ?_, ?_⟩ <;> apply hinj <;>
          simp only [hs, hm, h1, h0, hl, hwφ]
        · linear_combination hω
        · linear_combination hω
        · linear_combination hω
