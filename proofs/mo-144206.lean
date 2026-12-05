import OMAStatements.S_mo_144206
import Mathlib

/-!
In TrivSqZeroExt ℚ ℚ, eps * x = inr (x.fst) for eps = inr 1. Hence eps ≠ 0, eps * eps = 0,
eps * x = 0 iff x.fst = 0 iff x = eps * inl (x.snd), and eps * x = inr 1 ≠ 0 when x.fst = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have hmul : ∀ x : OMA.S_mo_144206.A,
      OMA.S_mo_144206.eps * x = TrivSqZeroExt.inr x.fst := by
    intro x
    ext <;> simp [OMA.S_mo_144206.eps]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp [OMA.S_mo_144206.eps] at this
  · rw [hmul]
    simp [OMA.S_mo_144206.eps]
  · intro x
    rw [hmul]
    constructor
    · intro h
      have hx : x.fst = 0 := by
        have := congrArg TrivSqZeroExt.snd h
        simpa using this
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      rw [hmul]
      ext
      · simp [hx]
      · simp
    · rintro ⟨y, rfl⟩
      rw [hmul]
      simp
  · intro x hx h
    rw [hmul, hx] at h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
