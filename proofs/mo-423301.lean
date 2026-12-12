import OMAStatements.S_mo_423301
import Mathlib

/-!
Swap the continuous time-derivative integral over the rectangle.
The difference of the spatial integrands is a total derivative
whose primitive vanishes at both boundary points.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_423301.main := by
  intro R t p pt b σ qx qxx bx ρ f g h hR ht f0 df dg cg ch dp dq dqx db _ _ _ cp pde init bd
  have cf : ContinuousOn f (Icc 0 R) := fun x hx => (df x hx).continuousAt.continuousWithinAt
  let K (s x : ℝ) := f x * pt s x
  have ck : ContinuousOn (Function.uncurry K) (Icc 0 t ×ˢ Icc 0 R) :=
    (cf.comp continuous_snd.continuousOn (fun _ hz => hz.2)).mul cp
  have ik : IntegrableOn (Function.uncurry K) (uIoc 0 t ×ˢ uIoc 0 R) := by
    rw [uIoc_of_le ht, uIoc_of_le hR]
    exact (ck.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  trans ∫ x in (0 : ℝ)..R, ∫ s in (0 : ℝ)..t, K s x
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hR]
    intro x hx
    have c : ContinuousOn (fun s => pt s x) (Icc 0 t) :=
      cp.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,hx⟩)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => p s x)
      (f' := fun s => pt s x) (a := 0) (b := t)
      (by rw [uIcc_of_le ht]; exact fun s hs => dp s hs x hx)
      (c.intervalIntegrable_of_Icc ht)
    dsimp only [K]
    rw [intervalIntegral.integral_const_mul, e, init x hx]
  rw [← intervalIntegral_intervalIntegral_swap ik]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  let Q := fun x => (σ s x)^2 * p s x
  let B := fun x => b s x * p s x
  let D := fun x => B x * g x + Q x * h x / 2
  let U := fun x => (f x * qx s x - g x * Q x)/2 - f x * B x
  have cQ : ContinuousOn Q (Icc 0 R) := fun x hx => (dq s hs x hx).continuousAt.continuousWithinAt
  have cB : ContinuousOn B (Icc 0 R) := fun x hx => (db s hs x hx).continuousAt.continuousWithinAt
  have cD : ContinuousOn D (Icc 0 R) := (cB.mul cg).add ((cQ.mul ch).div_const 2)
  have cK : ContinuousOn (K s) (Icc 0 R) :=
    ck.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,hx⟩)
  have du : ∀ x ∈ uIcc 0 R, HasDerivAt U (K s x - D x) x := by
    rw [uIcc_of_le hR]
    intro x hx
    have d := ((((df x hx).mul (dqx s hs x hx)).sub
      ((dg x hx).mul (dq s hs x hx))).div_const 2).sub ((df x hx).mul (db s hs x hx))
    apply d.congr_deriv
    unfold K D B Q
    rw [pde s hs x hx]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt du
    ((cK.sub cD).intervalIntegrable_of_Icc hR)
  rw [intervalIntegral.integral_sub (cK.intervalIntegrable_of_Icc hR)
    (cD.intervalIntegrable_of_Icc hR)] at e
  have z : U R - U 0 = 0 := by
    obtain ⟨z0,zR,zq⟩ := bd s hs
    simp [U, B, Q, f0, z0, zR, zq]
  dsimp only
  rw [sub_eq_zero.mp (e.trans z)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [D, B, Q]
  ring
