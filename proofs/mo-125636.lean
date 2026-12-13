import OMAStatements.S_mo_125636
import Mathlib

/-!
The supremum of the empty set lies below every translate of itself.
Thus the cone contains every vector and pointedness makes the space trivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_125636.main := by
  intro V _ _ _ hinf C hc _ hm _
  obtain ⟨u, _, hu⟩ := hm ∅
  have hall (x : V) : x ∈ C := by
    have h : x + u - u ∈ C := hu (x + u) (by simp)
    simpa using h
  have hz (x : V) := hc.2.2.2.1 x (hall x) (hall (-x))
  let _ : Subsingleton V := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact hinf (by infer_instance)
