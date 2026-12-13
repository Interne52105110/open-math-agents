import OMAStatements.S_mo_474290
import Mathlib

/-!
The determinant expansion gives the derivative at zero. For integration,
build the Leibniz formula from integrable coefficients, sums and multiplication
by the parameter. In dimension two, integrate the quadratic explicitly.
-/

open OMA.S_mo_474290 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_474290.main := by
  have point (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) :
      HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
    let P := (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det.divX.divX
    rw [show (fun t : ℝ => (1 + t • A).det) =
      fun t => 1 + A.trace*t + P.eval t * t^2 from
        funext fun t => Matrix.det_one_add_smul t A]
    have h := ((hasDerivAt_id' (0 : ℝ)).const_mul A.trace |>.const_add 1).add
      ((P.hasDerivAt 0).mul ((hasDerivAt_id' (0 : ℝ)).pow 2))
    simpa using! h
  have cubic (a b c d x : ℝ) :
      HasDerivAt (fun r : ℝ => a + b * r + c * r ^ 2 + d * r ^ 3)
        (b + 2*c*x + 3*d*x^2) x := by
    have h := hasDerivAt_id' x
    convert! (((h.const_mul b).const_add a).add ((h.pow 2).const_mul c)).add
      ((h.pow 3).const_mul d) using 1
    ring
  have third (a b c d : ℝ) :
      HasDerivAt (deriv (deriv (fun r : ℝ => a + b*r + c*r^2 + d*r^3))) (6*d) 0 := by
    rw [show deriv (fun r : ℝ => a + b*r + c*r^2 + d*r^3) =
      fun x => b + 2*c*x + 3*d*x^2 from funext fun x => (cubic a b c d x).deriv]
    have h2 : deriv (fun x : ℝ => b + 2*c*x + 3*d*x^2) = fun x => 2*c + 6*d*x := by
      funext x
      have h := hasDerivAt_id' x
      apply HasDerivAt.deriv
      convert! ((h.const_mul (2*c)).const_add b).add ((h.pow 2).const_mul (3*d)) using 1
      ring
    rw [h2]
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (6*d)).const_add (2*c)
  refine ⟨fun m A => ⟨by simp, point m A⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M _ m μ _ V A hm hC
    obtain ⟨C,hC⟩ := hC
    have area (x : ℝ) : ∃ d : M → ℝ,
        (∀ p, HasDerivAt (fun t : ℝ => (1 + t • A p).det) (d p) x) ∧
        HasDerivAt (tubeArea μ A) (∫ p, d p ∂μ) x := by
      let Good (f : ℝ → M → ℝ) : Prop :=
        (∀ t, Integrable (f t) μ) ∧ ∃ d : M → ℝ, Integrable d μ ∧
        (∀ p, HasDerivAt (fun t => f t p) (d p) x) ∧
        HasDerivAt (fun t => ∫ p, f t p ∂μ) (∫ p, d p ∂μ) x
      have base (w : M → ℝ) (hw : Integrable w μ) : Good (fun _ => w) := by
        refine ⟨fun _ => hw, fun _ => 0, integrable_zero _ _ _, fun p =>
          hasDerivAt_const x (w p), ?_⟩
        rw [integral_zero]
        exact hasDerivAt_const _ _
      have plus {f g : ℝ → M → ℝ} (hf : Good f) (hg : Good g) :
          Good (fun t p => f t p + g t p) := by
        obtain ⟨fi,d,di,dp,dh⟩ := hf
        obtain ⟨gi,e,ei,ep,eh⟩ := hg
        refine ⟨fun t => (fi t).add (gi t), fun p => d p + e p, di.add ei,
          fun p => (dp p).add (ep p), ?_⟩
        simp_rw [integral_add di ei, integral_add (fi _) (gi _)]
        exact dh.add eh
      have times {f : ℝ → M → ℝ} (hf : Good f) : Good (fun t p => t * f t p) := by
        obtain ⟨fi,d,di,dp,dh⟩ := hf
        refine ⟨fun t => (fi t).const_mul t, fun p => f x p + x*d p,
          (fi x).add (di.const_mul x), fun p => ?_, ?_⟩
        · simpa using! (hasDerivAt_id' x).mul (dp p)
        · rw [integral_add (fi x) (di.const_mul x)]
          simp_rw [integral_const_mul]
          simpa using! (hasDerivAt_id' x).mul dh
      have prod (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) (w : M → ℝ)
          (hw : Integrable w μ) :
          Good (fun t p => w p * ∏ i ∈ s, (1 + t • A p) (σ i) i) := by
        induction s using Finset.induction_on generalizing w with
        | empty => simpa using base w hw
        | @insert i s hi ih =>
          have ha := ih (fun p => w p * A p (σ i) i)
            (hw.mul_bdd (hm (σ i) i) (c := C)
              (Filter.Eventually.of_forall fun p => by simpa using hC p (σ i) i))
          let b := (1 : Matrix (Fin m) (Fin m) ℝ) (σ i) i
          have hb := ih (fun p => w p * b) (hw.mul_const b)
          convert! plus hb (times ha) using 1
          funext t p
          rw [Finset.prod_insert hi, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          dsimp [b]
          ring
      have sums (s : Finset (Equiv.Perm (Fin m))) :
          Good (fun t p => ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i, (1 + t • A p) (σ i) i) := by
        induction s using Finset.induction_on with
        | empty => simpa using base (fun _ => 0) (integrable_const 0)
        | @insert σ s hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact plus (prod σ Finset.univ (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℝ))
            (integrable_const _)) ih
      have hd : Good (fun t p => (1 + t • A p).det) := by
        simp_rw [Matrix.det_apply']
        exact sums Finset.univ
      obtain ⟨_,d,_,dp,dh⟩ := hd
      exact ⟨d,dp,dh⟩
    have hc : Continuous (tubeArea μ A) := continuous_iff_continuousAt.mpr fun x =>
      (area x).choose_spec.2.continuousAt
    obtain ⟨d,dp,dh⟩ := area 0
    have h0 : tubeArea μ A 0 = μ.real Set.univ := by simp [tubeArea]
    refine ⟨?_, ?_⟩
    · rw [← h0]
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add V
    · rwa [show (fun p => (A p).trace) = d from funext fun p =>
        (point m (A p)).unique (dp p)]
  · intro M _ μ _ V A hm hC
    obtain ⟨C,hC⟩ := hC
    have mul (i j : Fin 2) (w : M → ℝ) (hw : Integrable w μ) :
        Integrable (fun p => w p * A p i j) μ :=
      hw.mul_bdd (hm i j) (c := C)
        (Filter.Eventually.of_forall fun p => by simpa using hC p i j)
    have ent (i j : Fin 2) : Integrable (fun p => A p i j) μ := by
      simpa using mul i j (fun _ => 1) (integrable_const 1)
    have tr : Integrable (fun p => (A p).trace) μ := by
      simp only [Matrix.trace_fin_two]
      exact (ent 0 0).add (ent 1 1)
    have det : Integrable (fun p => (A p).det) μ := by
      simp only [Matrix.det_fin_two]
      exact (mul 1 1 _ (ent 0 0)).sub (mul 1 0 _ (ent 0 1))
    let B := μ.real Set.univ
    let T := ∫ p, (A p).trace ∂μ
    let D := ∫ p, (A p).det ∂μ
    have area : tubeArea μ A = fun t => B + T*t + D*t^2 := by
      funext t
      have e (p : M) : (1 + t • A p).det =
          1 + (A p).trace*t + (A p).det*t^2 := by
        simp [Matrix.det_fin_two, Matrix.trace_fin_two]
        ring
      unfold tubeArea
      simp_rw [e]
      have hi : Integrable (fun p => 1 + (A p).trace*t) μ :=
        (integrable_const 1).add (tr.mul_const t)
      rw [integral_add hi (det.mul_const (t^2)),
        integral_add (integrable_const 1) (tr.mul_const t), integral_mul_const,
        integral_mul_const]
      simp [B,T,D]
    have vol : tubeVolume V μ A = fun r => V + B*r + T/2*r^2 + D/3*r^3 := by
      funext r
      unfold tubeVolume
      rw [area]
      have h (x : ℝ) : HasDerivAt (fun t => V + B*t + T/2*t^2 + D/3*t^3)
          (B + T*x + D*x^2) x := by
        convert! cubic V B (T/2) (D/3) x using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    refine ⟨congrFun vol, ?_⟩
    intro g hg
    change D = _ at hg
    rw [vol, hg]
    convert! third V B (T/2) (4 * Real.pi * (1 - (g : ℝ)) / 3) using 1
    ring
  · intro r
    convert! ((hasDerivAt_id' r).pow 2).const_mul Real.pi using 1
    ring
  · intro R
    constructor
    · convert! (((hasDerivAt_id' (0 : ℝ)).const_add R).pow 3).const_mul
        (4/3*Real.pi) using 1
      ring
    · convert! third (4/3*Real.pi*R^3) (4*Real.pi*R^2) (4*Real.pi*R) (4/3*Real.pi) using 1
      · congr 2
        funext x
        ring
      · norm_num
        ring
  · intro R r
    constructor
    · convert! (((hasDerivAt_id' (0 : ℝ)).const_add r).pow 2).const_mul
        (2*Real.pi^2*R) using 1
      ring
    · convert! third (2*Real.pi^2*R*r^2) (4*Real.pi^2*R*r) (2*Real.pi^2*R) 0 using 1
      · congr 2
        funext x
        ring
      · norm_num
  · intro n V
    simpa using! ((hasDerivAt_id' (1 : ℝ)).pow n).mul_const V
