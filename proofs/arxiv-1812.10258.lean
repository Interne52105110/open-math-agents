import OMAStatements.S_arxiv_1812_10258
import Mathlib

/-!
Everything is a componentwise identity in a commutative ring. With `c = a * c'`, the rescaling
`(x₁, x₂) ↦ (x₁, a * x₂)` carries the product with parameter `c` to the product with parameter
`c'`, because `a * (a * c' * x₂ * y₂) = c' * (a * x₂) * (a * y₂)`. The other items are checked the
same way, using `a⁻¹ * (a * t) = t` and `(b * a) * t = b * (a * t)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258.main := by
  intro R _ a c c' hc f
  subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((1 : R), (a : R) * 0) = (1, 0)
    rw [mul_zero]
  · intro x y
    refine Prod.ext rfl ?_
    show (a : R) * (x.1 * y.2 + x.2 * y.1 + (a : R) * c' * x.2 * y.2)
      = x.1 * ((a : R) * y.2) + (a : R) * x.2 * y.1 + c' * ((a : R) * x.2) * ((a : R) * y.2)
    ring
  · intro x
    show (-((a : R) * c') * x.1, (a : R) * x.1, (a : R) * x.1, (a : R) ^ 2 * x.2)
      = ((a : R) * (-c' * x.1), (a : R) * x.1, (a : R) * x.1, (a : R) * ((a : R) * x.2))
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
    · show -((a : R) * c') * x.1 = (a : R) * (-c' * x.1)
      ring
    · show (a : R) ^ 2 * x.2 = (a : R) * ((a : R) * x.2)
      ring
  · intro x
    show (↑(a⁻¹) : R) * ((a : R) * x.2) = x.2
    exact Units.inv_mul_cancel_left a x.2
  · intro b x
    refine Prod.ext rfl ?_
    show (b : R) * ((a : R) * x.2) = ((b * a : Rˣ) : R) * x.2
    rw [Units.val_mul, mul_assoc]
