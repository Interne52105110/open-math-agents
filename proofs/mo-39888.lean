import OMAStatements.S_mo_39888
import Mathlib

/-!
Differentiate along the real and imaginary axes before projecting by either real-linear coordinate map. The two second derivatives cancel because the square of the imaginary unit is negative one.
-/

open OMA.S_mo_39888 in
theorem OMA.solution : type_of% @OMA.S_mo_39888.main := by
  intro n
  let z := fun x y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I
  have hom (t x y : ℝ) : z (t*x) (t*y) ^ n = ((t ^ n : ℝ) : ℂ) * z x y ^ n := by
    rw [Complex.ofReal_pow, ← mul_pow]
    unfold z
    push_cast
    ring
  have harm (L : ℂ →L[ℝ] ℝ) (x y : ℝ) :
      deriv (fun s => deriv (fun t => L (z t y ^ n)) s) x +
      deriv (fun s => deriv (fun t => L (z x t ^ n)) s) y = 0 := by
    have dx (s : ℝ) : HasDerivAt (fun t => z t y) 1 s := by
      simpa [z] using (hasDerivAt_id' s).ofReal_comp.add_const ((y : ℂ) * Complex.I)
    have dy (s : ℝ) : HasDerivAt (fun t => z x t) Complex.I s := by
      simpa [z] using ((hasDerivAt_id' s).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
    have ex : (fun s => deriv (fun t => L (z t y ^ n)) s) =
        fun s => L (n * z s y ^ (n-1) * 1) := by
      funext s
      exact (L.hasFDerivAt.comp_hasDerivAt s ((dx s).pow n)).deriv
    have ey : (fun s => deriv (fun t => L (z x t ^ n)) s) =
        fun s => L (n * z x s ^ (n-1) * Complex.I) := by
      funext s
      exact (L.hasFDerivAt.comp_hasDerivAt s ((dy s).pow n)).deriv
    rw [ex, ey]
    refine Eq.trans (congrArg₂ (· + ·)
      (L.hasFDerivAt.comp_hasDerivAt x ((((dx x).pow (n-1)).const_mul (n : ℂ)).mul_const 1)).deriv
      (L.hasFDerivAt.comp_hasDerivAt y ((((dy y).pow (n-1)).const_mul (n : ℂ)).mul_const Complex.I)).deriv) ?_
    rw [← map_add]
    convert L.map_zero using 2
    simp only [mul_assoc, Complex.I_mul_I]
    ring
  refine ⟨?_, ?_, harm Complex.reCLM, harm Complex.imCLM⟩
  · intro t x y
    simpa [-Complex.ofReal_pow, z, harmRe] using congrArg Complex.re (hom t x y)
  · intro t x y
    simpa [-Complex.ofReal_pow, z, harmIm] using congrArg Complex.im (hom t x y)
