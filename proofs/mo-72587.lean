import OMAStatements.S_mo_72587
import Mathlib

/-!
Use affine transformations in logarithmic coordinates with bivector coefficient y.
The dressing flow keeps y fixed and translates exp x. A Hamiltonian would be
constant along horizontal lines but have vertical derivative depending on x.
-/

open OMA.S_mo_72587 Real in
theorem OMA.solution : type_of% @OMA.S_mo_72587.main := by
  let G : PlaneLieGroup := {
    mul := fun p q => (p.1 + q.1, p.2 + exp p.1 * q.2)
    inv := fun p => (-p.1, -(exp (-p.1) * p.2))
    one := (0, 0)
    assoc := by intros; simp [exp_add, add_assoc, mul_assoc, mul_add]
    one_mul := by intros; simp
    mul_one := by intros; simp
    inv_mul := by intros; simp
    mul_inv := by intros; simp [← mul_assoc, ← exp_add]
    smooth_mul := by fun_prop
    smooth_inv := by fun_prop }
  let u := ContinuousLinearMap.fst ℝ ℝ ℝ
  let v := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hl (p q : Plane) :
      fderiv ℝ (G.mul p) q = u.prod (exp p.1 • v) := by
    exact ((u.hasFDerivAt.const_add p.1).prodMk
      ((v.hasFDerivAt.const_mul (exp p.1)).const_add p.2)).fderiv
  have hr (p q : Plane) :
      fderiv ℝ (fun r => G.mul r q) p =
        u.prod (v + q.2 • (exp p.1 • u)) := by
    exact ((u.hasFDerivAt.add_const q.1).prodMk
      (v.hasFDerivAt.add (u.hasFDerivAt.exp.mul_const q.2))).fderiv
  let B : MultiplicativeBivector G := {
    coeff := fun p => p.2
    smooth_coeff := by fun_prop
    multiplicative := by
      intro p q
      rw [hl, hr]
      simp [determinant, e₁, e₂, u, v, G, add_comm] }
  refine ⟨G, B, fun p => exp (-p.1) • v, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [v, e₁]
    fun_prop
  · simp [v, e₂]
    fun_prop
  · intro p q w
    rw [hl]
    change exp (-(p.1 + q.1)) * (exp p.1 * w.2) = exp (-q.1) * w.2
    rw [← mul_assoc, ← exp_add, show -(p.1 + q.1) + p.1 = -q.1 by ring]
  · intro hc
    obtain ⟨c, h0, h⟩ := hc (0, 1)
    have hd (t : ℝ) : HasDerivAt c (-(c t).2 * exp (-(c t).1), 0) t := by
      simpa [sharp, B, e₁, e₂, v] using h t
    have hy (t : ℝ) : (c t).2 = 1 := by
      have d (s : ℝ) : HasDerivAt (fun r => (c r).2) 0 s := (hd s).snd
      simpa [h0] using is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
        (fun s => (d s).deriv) t 0
    have dx (s : ℝ) : HasDerivAt (fun r => exp (c r).1 + r) 0 s := by
      have d : HasDerivAt (fun r => (c r).1) (-(c s).2 * exp (-(c s).1)) s := (hd s).fst
      have hh := d.exp.add (hasDerivAt_id' s)
      rw [hy, neg_one_mul, mul_neg, ← exp_add, add_neg_cancel, exp_zero, neg_add_cancel] at hh
      exact hh
    have hh := is_const_of_deriv_eq_zero (fun s => (dx s).differentiableAt)
      (fun s => (dx s).deriv) 1 0
    simp [h0] at hh
  · rintro ⟨H, hs, he⟩
    have dh (p : Plane) := (hs.differentiable (by simp) p).hasFDerivAt
    have hx (y : ℝ) (hy : y ≠ 0) (x : ℝ) :
        HasDerivAt (fun t => H (t, y)) 0 x := by
      have h := congrArg Prod.snd (he (x, y))
      simp [sharp, B, v, e₁, hy] at h
      have d : HasDerivAt (fun t => (t, y)) e₁ x :=
        (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
      exact h ▸ (dh (x, y)).comp_hasDerivAt x d
    have eq : (fun t => H (0, exp t)) = (fun t => H (1, exp t)) := by
      funext t
      have d := hx (exp t) (exp_ne_zero t)
      exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
        (fun s => (d s).deriv) 0 1
    have dy (x : ℝ) : HasDerivAt (fun t => H (x, exp t)) (exp (-x)) 0 := by
      have h := congrArg Prod.fst (he (x, exp 0))
      simp [sharp, B, v, e₂] at h
      have d : HasDerivAt (fun t => (x, exp t)) e₂ 0 := by
        simpa [e₂] using (hasDerivAt_const (0 : ℝ) x).prodMk (Real.hasDerivAt_exp 0)
      have hd := (dh (x, exp 0)).comp_hasDerivAt 0 d
      simp only [Function.comp_def, exp_zero] at hd
      rw [e₂, h] at hd
      exact hd
    have d := dy 0
    rw [eq] at d
    have h := Real.exp_injective (d.unique (dy 1))
    norm_num at h
