import OMAStatements.S_mo_230591
import Mathlib

/-!
The family `F s x = s` is smooth and an embedding of `ℝ` into `ℝ → ℝ` (evaluation at `0` is a left
inverse). Its tangent is the constant function `1`, which is nonzero, but the energy density of a
constant function vanishes, so the integral is `0`, not positive.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230591.main) := by
  intro h
  have hT : ∀ t, OMA.S_mo_230591.tangent (fun s (_ : ℝ) => s) t = fun _ => (1 : ℝ) := by
    intro t
    funext x
    simp only [OMA.S_mo_230591.tangent, deriv_id'']
  have hE : OMA.S_mo_230591.energyDensity (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = fun _ => 0 := by
    funext x
    simp only [OMA.S_mo_230591.energyDensity, deriv_const, zero_mul]
  have hemb : Topology.IsEmbedding (fun s (_ : ℝ) => s) :=
    Function.LeftInverse.isEmbedding (f := fun g : ℝ → ℝ => g 0) (g := fun s (_ : ℝ) => s)
      (fun _ => rfl) (continuous_apply 0) (continuous_pi fun _ => continuous_id)
  have key := h (fun s (_ : ℝ) => s) contDiff_fst hemb
    (fun s t => by rw [hT s, hT t, hE]; exact MeasureTheory.integrable_zero _ _ _) 0
    (by rw [hT 0]; intro h1; exact one_ne_zero (congrFun h1 0))
  rw [hT 0, hE, MeasureTheory.integral_zero] at key
  exact lt_irrefl _ key
