import OMAStatements.S_mo_71455
import Mathlib

/-!
Differentiate the quotient twice in one coordinate and interchange coordinates.
The two numerators cancel on the unit circle. For the norm, factor out the unit.
-/

open OMA.S_mo_71455 in
theorem OMA.solution : type_of% @OMA.S_mo_71455.main := by
  constructor
  · intro a b x y hab hxy
    have hd : (x - a)^2 + (y - b)^2 ≠ 0 := by
      intro h
      exact hxy (Prod.ext (by nlinarith [sq_nonneg (y-b)]) (by nlinarith [sq_nonneg (x-a)]))
    let F (y t : ℝ) := 1 - t^2 - y^2
    let D (a b y t : ℝ) := (t-a)^2 + (y-b)^2
    let N (a b y t : ℝ) := -2*t * D a b y t - F y t * (2*(t-a))
    have second (a b y x : ℝ) (hx : D a b y x ≠ 0) :
        deriv (fun s => deriv (fun t => poissonKernel a b t y) s) x =
        ((-2 * D a b y x - 2 * F y x) * D a b y x ^ 2 -
          N a b y x * (2 * D a b y x * (2*(x-a)))) / (D a b y x ^ 2)^2 := by
      have hf (t : ℝ) : HasDerivAt (F y) (-2*t) t := by
        simpa [F] using (((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).sub_const (y^2))
      have hg (t : ℝ) : HasDerivAt (D a b y) (2*(t-a)) t := by
        simpa [D] using ((((hasDerivAt_id' t).sub_const a).fun_pow 2).add_const ((y-b)^2))
      have he : (fun s => deriv (fun t => poissonKernel a b t y) s) =ᶠ[nhds x]
          (fun t => N a b y t / D a b y t ^ 2) := by
        filter_upwards [(hg x).continuousAt.eventually_ne hx] with t ht
        exact ((hf t).fun_div (hg t) ht).deriv
      rw [he.deriv_eq]
      have hn : HasDerivAt (N a b y) (-2 * D a b y x - 2 * F y x) x := by
        rw [show -2 * D a b y x - 2 * F y x =
          (-2 * 1 * D a b y x + -2 * x * (2*(x-a))) -
          (-2 * x * (2*(x-a)) + F y x * (2 * 1)) by ring]
        exact ((((hasDerivAt_id' x).const_mul (-2)).mul (hg x)).sub
          ((hf x).mul (((hasDerivAt_id' x).sub_const a).const_mul 2)))
      have hs : HasDerivAt (fun t => D a b y t ^ 2) (2 * D a b y x * (2*(x-a))) x := by
        simpa using (hg x).fun_pow 2
      exact (hn.fun_div hs (pow_ne_zero 2 hx)).deriv
    have swap : (fun t => poissonKernel a b x t) = (fun t => poissonKernel b a t x) := by
      funext t
      unfold OMA.S_mo_71455.poissonKernel
      rw [add_comm ((x-a)^2), sub_right_comm]
    rw [swap, second a b y x hd, second b a x y (by unfold D; rw [add_comm]; exact hd)]
    dsimp [N, D, F]
    rw [add_comm ((y-b)^2), ← add_div]
    apply div_eq_zero_iff.mpr
    left
    linear_combination -4 * ((x-a)^2 + (y-b)^2)^2 * hab
  · intro w u hw hu
    have h : u - w ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e, hu] at hw; exact lt_irrefl _ hw)
    have e : 1 - star w * u = star (u - w) * u := by
      rw [star_sub, sub_mul, Complex.star_def, Complex.conj_mul', hu]
      norm_num
    rw [e, norm_div, norm_mul, norm_star, hu, mul_one, div_self (norm_ne_zero_iff.mpr h)]
