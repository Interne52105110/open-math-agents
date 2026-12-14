import OMAStatements.S_mo_478668
import Mathlib

/-!
Differentiate the product twice using a local formula for its first derivative.
Constant multiplication commutes with the total derivative in the horizontal variable.
The two vanishing conditions then give the eigenvalue.
-/

open OMA.S_mo_478668 in
theorem OMA.solution : type_of% @OMA.S_mo_478668.main := by
  intro k f x y hy hf hff g
  let p := k / 2
  let a (t : ℝ) : ℂ := ↑(t ^ p)
  let b (t : ℝ) : ℂ := (p : ℂ) * ↑(t ^ (p - 1))
  have da (t : ℝ) (ht : 0 < t) : HasDerivAt a (b t) t := by
    simpa only [Complex.ofReal_mul] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).ofReal_comp
  have db := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hy.ne')).ofReal_comp.const_mul (p : ℂ)
  have ex (u : ℝ) : partialX g u y = a y * partialX f u y := by
    unfold partialX
    exact deriv_const_mul_field (a y)
  have exx : partialX (partialX g) x y = a y * partialX (partialX f) x y := by
    change deriv (fun u => partialX g u y) x = _
    rw [show (fun u => partialX g u y) = (fun u => a y * partialX f u y) from funext ex]
    exact deriv_const_mul_field (a y)
  have ey : (fun t => partialY g x t) =ᶠ[nhds y]
      (fun t => b t * f x t + a t * partialY f x t) := by
    filter_upwards [hf, Ioi_mem_nhds hy] with t ht ht'
    exact ((da t ht').mul ht.hasDerivAt).deriv
  have eyy := ((db.mul hf.self_of_nhds.hasDerivAt).add
    ((da y hy).mul hff.hasDerivAt)).deriv
  have eq : maassLaplacian k g x y =
      a y * (hypLaplacian k f x y + ((k / 2 * (1 - k / 2) : ℝ) : ℂ) * f x y) := by
    unfold maassLaplacian hypLaplacian
    rw [exx, ex]
    change -((y : ℂ) ^ 2) * (_ + deriv (fun t => partialY g x t) y) + _ = _
    rw [ey.deriv_eq.trans eyy]
    unfold partialY
    dsimp only [a, b, p]
    rw [Real.rpow_sub_one hy.ne' (k / 2 - 1), Real.rpow_sub_one hy.ne' (k / 2)]
    push_cast
    have yn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    rw [mul_add (Complex.I * (k : ℂ) * (y : ℂ)), show ∀ z : ℂ,
      Complex.I * (k : ℂ) * (y : ℂ) * (Complex.I * z) = -(k : ℂ) * y * z by
        intro z
        linear_combination (k : ℂ) * y * z * Complex.I_sq]
    field_simp
    ring
  refine ⟨eq, ?_⟩
  intro cr harm
  have hz : hypLaplacian k f x y = 0 := by
    unfold hypLaplacian
    rw [harm, cr, mul_zero, mul_zero, add_zero]
  refine ⟨hz, ?_⟩
  rw [eq, hz, zero_add]
  change a y * (_ * f x y) = _ * (a y * f x y)
  ring
