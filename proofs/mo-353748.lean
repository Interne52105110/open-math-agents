import OMAStatements.S_mo_353748
import Mathlib

/-!
Solve both linear systems explicitly. The Boolean identities force both inputs to vanish.
-/

open OMA.S_mo_353748 in
theorem OMA.solution : type_of% @OMA.S_mo_353748.main := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · intro x y
    simp only [angles, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨(x-y)/2, y, by omega, rfl⟩
    · rintro ⟨a,b,h,rfl⟩
      omega
  · intro x y
    refine ⟨y+2*x, -x, ?_, ?_⟩
    · simp only [Prod.mk.injEq]
      omega
    · intro i j h
      simp only [Prod.mk.injEq] at h ⊢
      omega
  · intro A B U V ra rb sa sb ca cb ha hb hu hv h
    obtain ⟨a,b,hab⟩ := h true
    have h1 := ha a
    have h2 := hb b
    rw [hu] at h1
    rw [hv] at h2
    revert hab h1 h2
    cases ra a <;> cases rb b <;> decide
