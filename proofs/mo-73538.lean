import OMAStatements.S_mo_73538
import Mathlib

/-!
Evaluating the line polynomial at t gives the value of p at x + t v. A real polynomial with
nonnegative second derivative is convex on the line, so p is convex along every segment, and
the sublevel sets of a convex function are convex.
-/

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := by
  intro p hp c
  have key : ∀ (x v : Fin 3 → ℝ) (t : ℝ), (OMA.S_mo_73538.linePolynomial p x v).eval t =
      MvPolynomial.eval (fun i => x i + v i * t) p := by
    intro x v t
    have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
      (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) p
    have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
      ext a
      simp
    have hg : (Polynomial.evalRingHom t ∘ fun i =>
        Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) = fun i => x i + v i * t := by
      funext i
      simp
    rw [hc, hg] at h
    exact h
  intro x hx y hy a b ha hb hab
  change MvPolynomial.eval x p ≤ c at hx
  change MvPolynomial.eval y p ≤ c at hy
  change MvPolynomial.eval (a • x + b • y) p ≤ c
  set q := OMA.S_mo_73538.linePolynomial p x (y - x) with hqdef
  have hd : deriv (fun t => q.eval t) = fun t => q.derivative.eval t :=
    funext fun _ => Polynomial.deriv q
  have hq : ConvexOn ℝ Set.univ (fun t => q.eval t) := by
    apply convexOn_univ_of_deriv2_nonneg q.differentiable
    · rw [hd]
      exact q.derivative.differentiable
    · intro t
      show 0 ≤ deriv (deriv (fun t => q.eval t)) t
      rw [hd, Polynomial.deriv]
      exact hp x (y - x) t
  have h1 := hq.2 (Set.mem_univ 0) (Set.mem_univ 1) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h1
  rw [hqdef, key x (y - x) b, key x (y - x) 0, key x (y - x) 1] at h1
  have e0 : (fun i => x i + (y - x) i * 0) = x := by
    funext i
    ring
  have e1 : (fun i => x i + (y - x) i * 1) = y := by
    funext i
    rw [Pi.sub_apply]
    ring
  have eb : (fun i => x i + (y - x) i * b) = a • x + b • y := by
    funext i
    rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination (-x i) * hab
  rw [e0, e1, eb] at h1
  have h2 := mul_le_mul_of_nonneg_left hx ha
  have h3 := mul_le_mul_of_nonneg_left hy hb
  have h4 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith
