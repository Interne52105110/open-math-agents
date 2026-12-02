import OMAStatements.S_mo_396623
import Mathlib

/-!
Alekseev-Groebner formula. Put Psi s = phi (x s, t - s). By the chain rule its
derivative is D (x s, t - s) (f (x s) + g (x s), -1), which by linearity and the
invariance hypothesis D (y, s) (0, 1) = D (y, s) (f y, 0) equals
D (x s, t - s) (g (x s), 0). The fundamental theorem of calculus gives the
integral as Psi t - Psi 0 = x t - phi (x 0, t).
-/

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t hφ0 hφ hD hx hint
  have hd : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun s => φ (x s, t - s)) (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => (x s, t - s)) (f (x s) + g (x s), -1) s := by
      have h := (hx s hs).prodMk ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      simpa using h
    have h2 := (hφ (x s, t - s)).comp_hasDerivAt s h1
    have heq : ((f (x s) + g (x s), -1) : E × ℝ) = (f (x s), 0) + (g (x s), 0) - (0, 1) := by
      ext <;> simp
    have hval : D (x s, t - s) (f (x s) + g (x s), -1) = D (x s, t - s) (g (x s), 0) := by
      rw [heq, map_sub, map_add, hD]
      abel
    rw [hval] at h2
    exact h2
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hI]
  simp only [sub_self, sub_zero, hφ0]
  abel
