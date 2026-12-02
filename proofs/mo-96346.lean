import OMAStatements.S_mo_96346
import Mathlib

/-!
The right adjoint `r` preserves all limits, so `r ⋙ G` preserves finite limits. If `l` is left
exact the composite `(r ⋙ G) ⋙ l` is left exact as a composite of left exact functors. If the
unit is invertible at every `G (r X)`, it gives a natural isomorphism from `r ⋙ G` to
`((r ⋙ G) ⋙ l) ⋙ r`, so the latter is left exact, and the fully faithful functor `r` reflects
limits, hence `(r ⋙ G) ⋙ l` is left exact.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_96346.main := by
  intro C D _ _ r l _ _ adj G _
  have h0 : PreservesLimitsOfSize.{0, 0} r := adj.rightAdjoint_preservesLimits
  have hr : PreservesFiniteLimits r := PreservesLimitsOfSize.preservesFiniteLimits r
  have hrG : PreservesFiniteLimits (r ⋙ G) := comp_preservesFiniteLimits r G
  refine ⟨fun hiso => ?_, fun hl => ?_⟩
  · have e : (r ⋙ G) ≅ ((r ⋙ G) ⋙ l) ⋙ r :=
      NatIso.ofComponents
        (fun X => @asIso D _ _ _ (adj.unit.app (G.obj (r.obj X))) (hiso X))
        (fun f => by exact adj.unit.naturality (G.map (r.map f)))
    have h1 : PreservesFiniteLimits (((r ⋙ G) ⋙ l) ⋙ r) := preservesFiniteLimits_of_natIso e
    have h2 : ReflectsLimitsOfSize.{0, 0} r := inferInstance
    exact preservesFiniteLimits_of_reflects_of_preserves ((r ⋙ G) ⋙ l) r
  · exact comp_preservesFiniteLimits (r ⋙ G) l
