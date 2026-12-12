import OMAStatements.S_mo_406586
import Mathlib

/-!
Differentiate the power and the weighted Wronskian by the product rule.
The limit forces the constant Wronskian to vanish, so the quotient is constant.
-/

open OMA.S_mo_406586 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_406586.main := by
  constructor
  · intro p a U LU l v Lv h hu hl
    rw [funext h] at hl
    rw [hl.unique ((hu.pow p).const_mul a)]
    ring
  · intro a q f g df dg df' dg' hf hg
    have hw (x : ℝ) : HasDerivAt (weightedWronskian a f g) 0 x := by
      have h := ((df x).hasDerivAt.mul (dg' x).hasDerivAt).sub
        ((df' x).hasDerivAt.mul (dg x).hasDerivAt)
      have he : deriv f x * (a x * deriv g x) + f x * deriv (fun t => a t * deriv g t) x -
          (deriv (fun t => a t * deriv f t) x * g x + a x * deriv f x * deriv g x) = 0 := by
        linear_combination g x * hf x - f x * hg x
      rw [← he]
      exact h
    have hc := is_const_of_deriv_eq_zero (fun x => (hw x).differentiableAt)
      (fun x => (hw x).deriv)
    refine ⟨hc, ?_⟩
    intro ht ha hn
    have hz (x : ℝ) : weightedWronskian a f g x = 0 := by
      apply tendsto_nhds_unique _ ht
      exact tendsto_const_nhds.congr (hc x)
    have hd (x : ℝ) : deriv (g / f) x = 0 := by
      rw [((dg x).hasDerivAt.div (df x).hasDerivAt (hn x)).deriv]
      apply div_eq_zero_iff.mpr
      left
      apply mul_left_cancel₀ (ha x)
      have h := hz x
      unfold weightedWronskian at h
      linear_combination h
    refine ⟨g 0 / f 0, fun x => (div_eq_iff (hn x)).mp ?_⟩
    exact is_const_of_deriv_eq_zero (dg.div df hn) hd x 0
