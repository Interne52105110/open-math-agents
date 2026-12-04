import OMAStatements.S_mo_290345
import Mathlib

/-!
Take the first coordinate function `f z = z 0`. It is linear, hence entire, and not constant. On
the closed polydisc of radius `r` its modulus is at most `r`, and it equals `r` at every point of
the skeleton, so every point of the skeleton is a maximum point.
-/

theorem OMA.solution : type_of% @OMA.S_mo_290345.main := by
  intro n hn
  refine ⟨fun z => z ⟨0, hn⟩, differentiable_apply _, ⟨fun _ => 0, fun _ => 1, by simp⟩, ?_⟩
  intro r _
  ext z
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, fun w hw => ?_⟩
    have hz := h ⟨0, hn⟩
    show ‖w ⟨0, hn⟩‖ ≤ ‖z ⟨0, hn⟩‖
    rw [hz]
    exact hw _
