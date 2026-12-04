import OMAStatements.S_mo_278995
import Mathlib

/-!
Everything follows from `curv k = d (k+1) ∘ d k`: if `curv k x = 0` then
`curv (k+1) (d k x) = d (k+2) (d (k+1) (d k x)) = d (k+2) 0 = 0`, and a family of subspaces on
which `d ∘ d` vanishes is contained in the kernels of the curvature.
-/

theorem OMA.solution : type_of% @OMA.S_mo_278995.main := by
  intro K _ V _ _ d curv hc
  refine ⟨fun k x hx => ?_, fun k x hx => ?_, fun S _ h2 k x hx => ?_⟩
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [hc] at hx ⊢
    rw [LinearMap.comp_apply] at hx ⊢
    rw [hx, map_zero]
  · rw [LinearMap.mem_ker, hc, LinearMap.comp_apply] at hx
    exact hx
  · rw [LinearMap.mem_ker, hc, LinearMap.comp_apply]
    exact h2 k x hx
