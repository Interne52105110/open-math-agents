import OMAStatements.S_mo_414033
import Mathlib

/-!
Disproof: take G₁ = PUnit, G₂ = ℝ (both contractible topological additive groups) and
X = PUnit. Then C(PUnit, PUnit) has one element while C(PUnit, ℝ) has two distinct constant
maps 0 and 1, so no additive equivalence exists.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414033.main) := by
  intro h
  obtain ⟨e⟩ := h PUnit ℝ PUnit
  have h1 : e.symm (ContinuousMap.const PUnit (0 : ℝ)) =
      e.symm (ContinuousMap.const PUnit (1 : ℝ)) :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  have h2 := congrArg (fun g : C(PUnit, ℝ) => g PUnit.unit) (e.symm.injective h1)
  simp at h2
