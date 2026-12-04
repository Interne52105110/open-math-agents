import OMAStatements.S_mo_144057
import Mathlib

/-!
The map `Complex.I • id` is not in the range: evaluating at `1` and taking imaginary parts, a rational
number has imaginary part `0` while `Complex.I` has imaginary part `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_144057.main := by
  intro h
  obtain ⟨f, hf⟩ := h (Complex.I • LinearMap.id)
  have h1 := congrArg (fun g : ℂ →ₗ[ℂ] ℂ => (g 1).im) hf
  simp at h1
