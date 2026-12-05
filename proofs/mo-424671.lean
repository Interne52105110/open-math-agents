import OMAStatements.S_mo_424671
import Mathlib

/-!
All identities are direct 2x2 matrix computations; for the rotation, cos(-t) = cos t and
sin(-t) = -sin t. In ZMod 2, -1 = 1 by computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424671.main := by
  intro J L R
  refine ⟨?_, ?_, fun t => ?_, by decide⟩
  · show !![(1 : ℝ), 0; 0, -1] * !![1, 0; 0, -1] = 1
    simp [Matrix.one_fin_two]
  · show !![(1 : ℝ), 0; 0, -1] * !![0, -1; 1, 0] * !![1, 0; 0, -1] = -!![0, -1; 1, 0]
    simp
  · show !![(1 : ℝ), 0; 0, -1] * !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]
      * !![1, 0; 0, -1] = !![Real.cos (-t), -Real.sin (-t); Real.sin (-t), Real.cos (-t)]
    simp
