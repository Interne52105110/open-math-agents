import OMAStatements.S_mo_407696
import Mathlib

/-!
The arctangent is a smooth bijection from the real line onto the interval `(-π/2, π/2)`, with
smooth inverse the tangent (smooth where the cosine does not vanish). Smoothness of a map into an
open submanifold is tested after composing with the inclusion, and smoothness of a map defined on
an open submanifold is the smoothness of the ambient map at each point.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407696.main := by
  have hmem : ∀ x : ℝ, Real.arctan x ∈ OMA.S_mo_407696.interval := Real.arctan_mem_Ioo
  let e : ℝ ≃ OMA.S_mo_407696.interval :=
    { toFun := fun x => ⟨Real.arctan x, hmem x⟩
      invFun := fun y => Real.tan y.1
      left_inv := fun x => Real.tan_arctan x
      right_inv := fun y => by
        have hy : y.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := y.2
        exact Subtype.ext (Real.arctan_tan hy.1 hy.2) }
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
    exact contMDiff_iff_contDiff.mpr Real.contDiff_arctan
  · intro y
    have hy : y.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := y.2
    show ContMDiffAt _ _ _ (fun x : OMA.S_mo_407696.interval => Real.tan x) y
    rw [contMDiffAt_subtype_iff]
    exact contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo hy).ne')
