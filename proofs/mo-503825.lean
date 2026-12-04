import OMAStatements.S_mo_503825
import Mathlib

/-!
Differentiate u * v three times with the product rule, using u'' = -u and v'' = -v.
The third derivative equals -4 times the first one, so the sum vanishes (checked by ring).
-/

theorem OMA.solution : type_of% @OMA.S_mo_503825.main := by
  intro u v du dv hu' hv' x
  have hu : ∀ y, HasDerivAt u (deriv u y) y := fun y => (du y).hasDerivAt
  have hv : ∀ y, HasDerivAt v (deriv v y) y := fun y => (dv y).hasDerivAt
  have s1 : ∀ y, HasDerivAt (u * v) (deriv u y * v y + u y * deriv v y) y :=
    fun y => (hu y).mul (hv y)
  have d1 : deriv (u * v) = fun y => deriv u y * v y + u y * deriv v y :=
    funext fun y => (s1 y).deriv
  have s2 : ∀ y, HasDerivAt (fun z => deriv u z * v z + u z * deriv v z)
      ((-u y) * v y + deriv u y * deriv v y + (deriv u y * deriv v y + u y * (-v y))) y :=
    fun y => ((hu' y).mul (hv y)).add ((hu y).mul (hv' y))
  have d2 : deriv (deriv (u * v)) = fun y =>
      (-u y) * v y + deriv u y * deriv v y + (deriv u y * deriv v y + u y * (-v y)) := by
    rw [d1]
    exact funext fun y => (s2 y).deriv
  have s3 : HasDerivAt (fun z =>
      (-u z) * v z + deriv u z * deriv v z + (deriv u z * deriv v z + u z * (-v z)))
      ((-deriv u x) * v x + (-u x) * deriv v x + ((-u x) * deriv v x + deriv u x * (-v x))
        + (((-u x) * deriv v x + deriv u x * (-v x)) + (deriv u x * (-v x) + u x * (-deriv v x))))
      x :=
    ((((hu x).neg.mul (hv x)).add ((hu' x).mul (hv' x))).add
      (((hu' x).mul (hv' x)).add ((hu x).mul (hv x).neg)))
  rw [d2, s3.deriv, (s1 x).deriv]
  ring
