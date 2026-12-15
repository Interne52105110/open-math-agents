import OMAStatements.S_mo_497900
import Mathlib

/-!
Scalar tests identify the derivatives supplied by smooth secants.
On a two-parameter plot the derivative on the diagonal is the sum
of the two axial derivatives. Apply this also to the differential,
then integrate the first-order remainder by the mean value estimate.
-/

open OMA.S_mo_497900 Filter in
open scoped ContDiff Topology Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_497900.main := by
  intro E _ _ _ _ hE U hU φ hφ Γ c hc hp
  have shift (f : ℝ → ℝ) (t a : ℝ) :
      HasDerivAt (fun s => f (t + s)) a 0 ↔ HasDerivAt f a t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp
  have make (z : ℝ → E) (hz : WeakPlot z) :
      ∃ v, WeakPlot v ∧ (∀ w, IsCurveDerivative z w ↔ w = v) ∧
        ∀ t, ∃ q : ℝ → E, WeakPlot q ∧ q 0 = v t ∧ ∀ s : ℝ, z (t+s) = z t + s • q s := by
    choose q hq eq using hE z hz
    let v := fun t => q t 0
    have hv : IsCurveDerivative z v := by
      intro t l
      apply (shift _ t _).mp
      have h := (hasDerivAt_id' (0 : ℝ)).mul
        (((hq t l).differentiable (by simp)) 0).hasDerivAt
      simpa [eq t, map_add, map_smul, v] using h.const_add (l (z t))
    refine ⟨v, ?_, ?_, fun t => ⟨q t, hq t, rfl, eq t⟩⟩
    · intro l
      rw [show (fun t => l (v t)) = deriv (fun s => l (z s)) from
        funext fun t => (hv t l).deriv.symm]
      exact (contDiff_infty_iff_deriv.mp (hz l)).2
    · intro w
      refine ⟨fun hw => funext fun t => ?_, fun e => e.symm ▸ hv⟩
      exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
        fun l => (hw t l).unique (hv t l)
  obtain ⟨v, hv, uv, sv⟩ := make c hc
  obtain ⟨b, _, ub, sb⟩ := make v hv
  refine ⟨v, b, uv, ub, ?_⟩
  have diag (F : ℝ × ℝ → ℝ) (h : ContDiffAt ℝ ∞ F (0,0)) :
      HasDerivAt (fun t => F (t,t))
        (deriv (fun t => F (t,0)) 0 + deriv (fun t => F (0,t)) 0) 0 := by
    have d := (h.differentiableAt (by simp)).hasFDerivAt
    have i := hasDerivAt_id' (0 : ℝ)
    have z := hasDerivAt_const (0 : ℝ) (0 : ℝ)
    let L := fderiv ℝ F (0,0)
    have h₁ : HasDerivAt (fun t => F (t,0)) (L (1,0)) 0 :=
      d.comp_hasDerivAt (f := fun t => (t,0)) 0 (i.prodMk z)
    have h₂ : HasDerivAt (fun t => F (0,t)) (L (0,1)) 0 :=
      d.comp_hasDerivAt (f := fun t => (0,t)) 0 (z.prodMk i)
    rw [h₁.deriv, h₂.deriv, ← map_add, show ((1,0) : ℝ × ℝ) + (0,1) = (1,1) by simp]
    exact d.comp_hasDerivAt (f := fun t => (t,t)) 0 (i.prodMk i)
  have chain (ψ : E → ℝ) (hψ : PlotSmooth U ψ) (t : ℝ) (ht : c t ∈ U) :
      HasDerivAt (fun s => ψ (c s)) (differential ψ (c t) (v t)) t := by
    obtain ⟨q, hq, eq, he⟩ := sv t
    let P := fun x : ℝ × ℝ => c t + x.1 • q x.2
    have hw : WeakPlot P := by
      intro l
      simp only [P, map_add, map_smul, smul_eq_mul]
      exact contDiff_const.add (contDiff_fst.mul ((hq l).comp contDiff_snd))
    have H := diag _ (hψ P hw (0,0) (by simpa [P] using ht))
    apply (shift _ t _).mp
    simpa [P, eq, he, differential] using H
  have smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      (x y : P → E) (hx : WeakPlot x) (hy : WeakPlot y) (t : P) (ht : x t ∈ U) :
      ContDiffAt ℝ ∞ (fun s => differential φ (x s) (y s)) t := by
    let f := fun (s : P) (r : ℝ) => φ (x s + r • y s)
    have hw : WeakPlot (fun p : P × ℝ => x p.1 + p.2 • y p.1) := by
      intro l
      simp only [map_add, map_smul, smul_eq_mul]
      exact ((hx l).comp contDiff_fst).add (contDiff_snd.mul ((hy l).comp contDiff_fst))
    have H : ContDiffAt ℝ ∞ (Function.uncurry f) (t, (0 : ℝ)) :=
      hφ _ hw _ (by simpa using ht)
    have D : ContDiffAt ℝ ∞ (fun s => fderiv ℝ (f s) 0) t :=
      H.fderiv (g := fun _ => 0) contDiffAt_const le_rfl
    exact D.clm_apply contDiffAt_const
  let p := c 0
  have lin (x y : E) :
      differential φ p (x+y) = differential φ p x + differential φ p y := by
    let P := fun z : ℝ × ℝ => p + (z.1 • x + z.2 • y)
    have hw : WeakPlot P := by
      intro l
      simp only [P, map_add, map_smul, smul_eq_mul]
      fun_prop
    have H := (diag _ (hφ P hw (0,0) (by simpa [P, p] using hp))).deriv
    simpa [P, differential, smul_add] using H
  have scale (t : ℝ) (x : E) : differential φ p (t • x) = t * differential φ p x := by
    have hw : WeakPlot (fun s : ℝ => p + s • x) := by
      intro l
      simp only [map_add, map_smul, smul_eq_mul]
      fun_prop
    have d := ((hφ _ hw 0 (by simpa [p] using hp)).differentiableAt (by simp)).hasDerivAt
    have H := d.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).mul_const t) (by simp)
    simpa [Function.comp_def, differential, smul_smul, mul_comm] using H.deriv
  let a := differential φ p (v 0)
  let A := differential (fun x => differential φ x (v 0)) p (v 0) + differential φ p (b 0)
  let g := fun t => differential φ (c t) (v t)
  have dg : HasDerivAt g A 0 := by
    obtain ⟨q,hq,eq,he⟩ := sb 0
    let x := fun z : ℝ × ℝ => c z.1
    let y := fun z : ℝ × ℝ => v 0 + z.2 • q z.1
    have hx : WeakPlot x := fun l => (hc l).comp contDiff_fst
    have hy : WeakPlot y := by
      intro l
      simp only [y, map_add, map_smul, smul_eq_mul]
      exact contDiff_const.add (contDiff_snd.mul ((hq l).comp contDiff_fst))
    have D := diag _ (smooth x y hx hy (0,0) hp)
    have hψ : PlotSmooth U (fun x => differential φ x (v 0)) := by
      intro P _ _ _ z hz
      exact smooth z (fun _ => v 0) hz (fun _ => contDiff_const)
    have d := (chain (fun x => differential φ x (v 0)) hψ 0 hp).deriv
    have e : ∀ s : ℝ, v 0 + s • q s = v s := by simpa using fun s => (he s).symm
    have r : deriv (fun s : ℝ => differential φ p (v 0 + s • b 0)) 0 =
        differential φ p (b 0) := by
      simp_rw [lin, scale]
      simp
    simp only [x,y,e,eq,zero_smul,add_zero] at D
    unfold p at r
    rw [d,r] at D
    exact D
  have cancel : covariantHessian Γ φ (c 0) (v 0) (v 0) +
      differential φ (c 0) (covariantAcceleration Γ (c 0) (v 0) (b 0)) = A := by
    unfold covariantHessian covariantAcceleration A p
    rw [lin]
    ring
  rw [cancel]
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp ((hU c hc).mem_nhds (show (0 : ℝ) ∈ c ⁻¹' U from hp))
  let f := fun t : ℝ => φ (c t) - (φ (c 0) + t*a + t^2/2*A)
  let f' := fun t : ℝ => g t - g 0 - (t-0) • A
  have hf : ∀ t ∈ Metric.ball (0 : ℝ) ε, HasDerivWithinAt f (f' t) (Metric.ball 0 ε) t := by
    intro t ht
    have i := hasDerivAt_id' t
    have D := (chain φ hφ t (hs ht)).sub (((i.mul_const a).const_add (φ (c 0))).add
      (((hasDerivAt_pow 2 t).div_const 2).mul_const A))
    apply HasDerivAt.hasDerivWithinAt
    rw [show f' t = differential φ (c t) (v t) -
        ((1 * a) + (((2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ) / 2 * A)) by
      simp [f',g,a,p]
      ring]
    exact D
  have H := (convex_ball (0 : ℝ) ε).isLittleO_pow_succ_real (n := 1)
    (Metric.mem_ball_self hε) hf (by
      rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hε)]
      simp only [pow_one]
      exact dg.isLittleO)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hε)] at H
  simpa [f,a,p] using H
