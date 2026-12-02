import OMAStatements.S_arxiv_2109_02397
import Mathlib

/-!
With `a = exp (ψ x)` the derivative of `exp ψ • φ` is `a • Dφ + (a • Dψ).smulRight (φ x)`.
Since `‖φ‖ ^ 2` is locally constant, its derivative `2 ⟪φ x, Dφ ·⟫` vanishes, and `‖φ x‖ = 1`.
Expanding the squares coordinatewise, the identity is a linear combination of these relations.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_02397.main := by
  intro φ ψ x hφ hψ hev
  set a := Real.exp (ψ x) with ha
  have hapos : 0 < a := Real.exp_pos _
  have hF : fderiv ℝ (fun y => Real.exp (ψ y) • φ y) x =
      a • fderiv ℝ φ x + (a • fderiv ℝ ψ x).smulRight (φ x) :=
    (hψ.hasFDerivAt.exp.smul hφ.hasFDerivAt).fderiv
  have key : ∀ i j : Fin 2,
      fderiv ℝ (fun y => Real.exp (ψ y) • φ y) x (EuclideanSpace.single j 1) i =
        a * fderiv ℝ φ x (EuclideanSpace.single j 1) i +
          a * fderiv ℝ ψ x (EuclideanSpace.single j 1) * φ x i := by
    intro i j
    rw [hF]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hφx : ‖φ x‖ = 1 := hev.self_of_nhds
  have hU : φ x 0 ^ 2 + φ x 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (φ x)
    rw [hφx, Fin.sum_univ_two] at h
    linarith
  have hg : HasFDerivAt (fun y => ‖φ y‖ ^ 2) (2 • (innerSL ℝ (φ x)).comp (fderiv ℝ φ x)) x :=
    hφ.hasFDerivAt.norm_sq
  have hconst : (fun y => ‖φ y‖ ^ 2) =ᶠ[nhds x] fun _ => (1 : ℝ) :=
    hev.mono fun y hy => by show ‖φ y‖ ^ 2 = 1; rw [hy, one_pow]
  have h0 : (2 • (innerSL ℝ (φ x)).comp (fderiv ℝ φ x)) = 0 := by
    rw [← hg.fderiv, hconst.fderiv_eq]
    exact fderiv_const_apply _
  have orth : ∀ j : Fin 2,
      φ x 0 * fderiv ℝ φ x (EuclideanSpace.single j 1) 0 +
        φ x 1 * fderiv ℝ φ x (EuclideanSpace.single j 1) 1 = 0 := by
    intro j
    have h := congrArg (fun L => L (EuclideanSpace.single j 1)) h0
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      _root_.zero_apply, PiLp.inner_apply, Fin.sum_univ_two] at h
    simp only [RCLike.inner_apply, conj_trivial, nsmul_eq_mul, Nat.cast_ofNat] at h
    linarith
  have hnorm : ‖a • φ x‖ ^ 2 = a ^ 2 := by
    rw [norm_smul, hφx, mul_one, Real.norm_eq_abs, abs_of_pos hapos]
  rw [hnorm]
  simp only [key, Fin.sum_univ_two]
  linear_combination (2 * a ^ 2 * fderiv ℝ ψ x (EuclideanSpace.single 0 1)) * orth 0 +
    (2 * a ^ 2 * fderiv ℝ ψ x (EuclideanSpace.single 1 1)) * orth 1 +
    (a ^ 2 * (fderiv ℝ ψ x (EuclideanSpace.single 0 1) ^ 2 +
      fderiv ℝ ψ x (EuclideanSpace.single 1 1) ^ 2)) * hU
