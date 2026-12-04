import OMAStatements.S_mo_392511
import Mathlib

/-!
Counterexample: the frames `P t x = (x.1, x.2 + t * conj x.1)` vary holomorphically, and the
standard Kähler form `w x y = Im (conj x.1 * y.1 + conj x.2 * y.2)` is compatible with `P 0`,
but for `t = ρ * I` with small `ρ > 0` the invariance under `I` fails on `(1,0), (0,1)`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392511.main) := by
  intro hmain
  obtain ⟨P, hP, hPs⟩ : ∃ P : ℂ → ((ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ)),
      (∀ t x, P t x = (x.1, x.2 + t * (starRingEnd ℂ) x.1)) ∧
      (∀ t y, (P t).symm y = (y.1, y.2 - t * (starRingEnd ℂ) y.1)) :=
    ⟨fun t =>
      { toFun := fun x => (x.1, x.2 + t * (starRingEnd ℂ) x.1)
        map_add' := fun a b => Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add, map_add]; ring)
        map_smul' := fun c a => Prod.ext rfl (by
          simp only [Prod.smul_snd, Prod.smul_fst, Complex.real_smul, map_mul, Complex.conj_ofReal,
            RingHom.id_apply]
          ring)
        invFun := fun y => (y.1, y.2 - t * (starRingEnd ℂ) y.1)
        left_inv := fun x => Prod.ext rfl (by simp)
        right_inv := fun y => Prod.ext rfl (by simp) },
      fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) →ₗ[ℝ] ℝ, ∀ x y,
      w x y = x.1.re * y.1.im - x.1.im * y.1.re + (x.2.re * y.2.im - x.2.im * y.2.re) :=
    ⟨LinearMap.mk₂ ℝ
      (fun x y : ℂ × ℂ => x.1.re * y.1.im - x.1.im * y.1.re + (x.2.re * y.2.im - x.2.im * y.2.re))
      (fun a b n => by simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]; ring)
      (fun c a n => by
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring)
      (fun a b n => by simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]; ring)
      (fun c a n => by
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring),
      fun _ _ => rfl⟩
  have H1 : ∀ x : ℂ × ℂ, DifferentiableOn ℂ (fun t => P t x) (Metric.ball 0 1) := by
    intro x
    simp only [hP]
    fun_prop
  have H2 : ∀ x, w x x = 0 := by
    intro x
    rw [hw]
    ring
  have hP0 : ∀ y, (P 0).symm y = y := by
    intro y
    rw [hPs]
    simp
  have H3 : OMA.S_mo_392511.KahlerAt (P 0) w := by
    refine ⟨fun x y => ?_, fun x hx => ?_⟩
    · rw [hP0, hP0, hP0, hP0, hw, hw]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      ring
    · rw [hP0, hP0, hw]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      have h1 : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hx (Prod.ext hc.1 hc.2)
      have e1 := Complex.normSq_apply x.1
      have e2 := Complex.normSq_apply x.2
      have n1 := Complex.normSq_nonneg x.1
      have n2 := Complex.normSq_nonneg x.2
      rcases h1 with h | h
      · have := Complex.normSq_pos.mpr h
        nlinarith
      · have := Complex.normSq_pos.mpr h
        nlinarith
  obtain ⟨r, hr, hall⟩ := hmain P H1 w H2 H3
  set ρ : ℝ := min r 1 / 2 with hρ
  have hρpos : 0 < ρ := by
    have : 0 < min r 1 := lt_min hr one_pos
    linarith
  have hmr : min r 1 ≤ r := min_le_left _ _
  have hm1 : min r 1 ≤ 1 := min_le_right _ _
  have hnorm : ‖(ρ : ℂ) * Complex.I‖ = ρ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hρpos]
  have hk := (hall ((ρ : ℂ) * Complex.I) (by rw [hnorm]; exact hρpos) (by rw [hnorm]; linarith)
    (by rw [hnorm]; linarith)).1 (1, 0) (0, 1)
  rw [hPs, hPs, hPs, hPs, hw, hw] at hk
  simp [Complex.mul_re, Complex.mul_im] at hk
  linarith
