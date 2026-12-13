import OMAStatements.S_mo_306825
import Mathlib

/-!
The derivative of the positive radius is its negative, so the geodesic curvature cannot vanish.
-/

open OMA.S_mo_306825 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306825.main) := by
  rintro ⟨u, -, h⟩
  have hd : HasDerivAt pseudosphereRadius (Real.exp (-u) * (-1)) u :=
    (hasDerivAt_id' u).neg.exp
  unfold parallelGeodesicCurvature at h
  rw [hd.deriv] at h
  simp [pseudosphereRadius, Real.exp_ne_zero] at h
