import OMAStatements.S_mo_448682
import Mathlib

/-!
Evaluation gives the unique map with prescribed coordinates.
The constant unit length distinguishes a coordinate from zero.
-/

open OMA.S_mo_448682 in
theorem OMA.solution : type_of% @OMA.S_mo_448682.main := by
  intro k M _ _ α _ n
  constructor
  · intro l
    refine ⟨MvPolynomial.aeval (fun i => α (l (nodeGenerator i))), ?_, ?_⟩
    · intro i
      simp
    · intro g hg
      ext i
      simpa using hg i
  constructor
  · intro l f hf
    constructor
    · rintro rfl i
      rw [← hf i]
      simp [origin]
    · intro h
      ext i
      rw [hf i, h i]
      simp [origin]
  · intro hn
    refine ⟨1, MvPolynomial.aeval (fun _ : Fin n => (1 : k)), ?_, ?_⟩
    · intro i
      simp
    · intro h
      have e := DFunLike.congr_fun h (MvPolynomial.X (⟨0, hn⟩ : Fin n))
      simp [origin] at e
