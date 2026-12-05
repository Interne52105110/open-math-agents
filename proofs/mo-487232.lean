import OMAStatements.S_mo_487232
import Mathlib

/-!
The graph is the range of the continuous map x ↦ (x, u x) defined on the path-connected space
ℝⁿ, hence it is path-connected.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have e : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} =
      Set.range (fun x : EuclideanSpace ℝ (Fin n) => (x, u x)) := by
    ext p
    constructor
    · intro h
      exact ⟨p.1, Prod.ext rfl h.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  rw [e]
  exact isPathConnected_range (continuous_id.prodMk hu)
