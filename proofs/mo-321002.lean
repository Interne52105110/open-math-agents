import OMAStatements.S_mo_321002
import Mathlib

/-!
Take the range of the induced homomorphism on units and apply transitivity of norms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321002.main := by
  intro K E L _ _ _ _ _ _ _ _ _
  refine ⟨⟨(Units.map (Algebra.norm K (S := L))).range, ?_⟩, ?_⟩
  · intro k
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Units.val hx⟩,
      fun ⟨x, hx⟩ => ⟨x, Units.ext hx⟩⟩
  · intro x
    exact ⟨Units.map (Algebra.norm E (S := L)) x, Algebra.norm_norm (R := K) (S := E) (a := (x : L))⟩
