import OMAStatements.S_mo_130696
import Mathlib

/-!
Compare two presentations of the same constant, moving the identity function between factors.
-/

open OMA.S_mo_130696 in
theorem OMA.solution : type_of% @OMA.S_mo_130696.main := by
  intro t
  rintro ⟨B,h⟩
  have e (a f : ℂ → ℂ) (ha : Differentiable ℂ a) (hf : Differentiable ℂ f)
      (he : ∀ z, a z * f z = z) :
      B (fun _ => t) = -(a 0 * deriv f 0) := by
    have H : tensorCoeff a f (fun z => t-z) (fun _ => 1) = fun _ => t := by
      funext z
      simp [tensorCoeff, he]
    have hh := h _ _ _ _ ha hf (by fun_prop) (by fun_prop) H
    rw [H] at hh
    simpa using hh
  have h1 := e (fun _ => 1) id (by fun_prop) (by fun_prop) (by simp)
  have h2 := e id (fun _ => 1) (by fun_prop) (by fun_prop) (by simp)
  simpa using h1.symm.trans h2
