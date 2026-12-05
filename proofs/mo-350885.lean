import OMAStatements.S_mo_350885
import Mathlib

/-!
The statement is false: differentiating `c ∘ e = J * b` produces an extra term `b * dJ`.
Counterexample: `e (x, y) = (x, y * exp x)` (a global diffeomorphism), `b = 1`, `c q = exp q.1`.
Then `J = exp x`, the hypothesis holds, but at the origin the left side evaluated at `(1, 0)`
is `1` while the right side is `0`.
-/

open scoped ContDiff in
open OMA.S_mo_350885 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350885.main) := by
  intro main
  let f : Plane → Plane := fun p => (p.1, p.2 * Real.exp p.1)
  let g : Plane → Plane := fun p => (p.1, p.2 * Real.exp (-p.1))
  have hf : ContDiff ℝ ∞ f :=
    contDiff_fst.prodMk (contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst))
  have hg : ContDiff ℝ ∞ g :=
    contDiff_fst.prodMk (contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst.neg))
  let H : Plane ≃ₜ Plane :=
    { toFun := f
      invFun := g
      left_inv := fun p => Prod.ext rfl (by
        simp only [f, g]
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
      right_inv := fun p => Prod.ext rfl (by
        simp only [f, g]
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
      continuous_toFun := hf.continuous
      continuous_invFun := hg.continuous }
  have hfe : ∀ p : Plane, fderiv ℝ f p = (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := fun p =>
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.mul
      ((Real.hasDerivAt_exp p.1).comp_hasFDerivAt p hasFDerivAt_fst))).fderiv
  have hfc : ∀ q : Plane, fderiv ℝ (fun q : Plane => Real.exp q.1) q =
      Real.exp q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := fun q =>
    ((Real.hasDerivAt_exp q.1).comp_hasFDerivAt q hasFDerivAt_fst).fderiv
  have hA : ∀ p : Plane, areaFactor (fderiv ℝ f p) = Real.exp p.1 := by
    intro p
    rw [hfe p]
    simp [areaFactor]
  have h := main H.toOpenPartialHomeomorph (fun _ => (1 : ℝ)) (fun q => Real.exp q.1)
    hf.contDiffOn hg.contDiffOn contDiffOn_const
    (Real.contDiff_exp.comp contDiff_fst).contDiffOn
    (fun p _ => by
      change Real.exp p.1 = areaFactor (fderiv ℝ f p) * 1
      rw [hA, mul_one]) 0 (Set.mem_univ _)
  change (fderiv ℝ (fun q : Plane => Real.exp q.1) (f 0)).comp (fderiv ℝ f 0) =
    areaFactor (fderiv ℝ f 0) • fderiv ℝ (fun _ : Plane => (1 : ℝ)) 0 at h
  rw [hfc, hfe, fderiv_const_apply] at h
  have h1 := congrArg (fun T : Plane →L[ℝ] ℝ => T (1, 0)) h
  simp [f] at h1
