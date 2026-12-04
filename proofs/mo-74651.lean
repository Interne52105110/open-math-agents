import OMAStatements.S_mo_74651
import Mathlib

/-!
Apply the Riemann-Roch identity to `L = K` and to `L = 0` and add the two equations: the left
sides cancel, which gives `deg K + 2 * (1 - g) = 0` with `deg K = deg A + deg N`. Subtracting
this from `deg A + deg N + (1 - g) = 0` shows that the latter holds exactly when `g = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_74651.main := by
  intro P _ deg h g A N K adj rr
  subst adj
  have h1 := rr (A + N)
  have h2 := rr 0
  rw [sub_self, map_add] at h1
  rw [sub_zero, map_zero] at h2
  refine ⟨by omega, by omega⟩
