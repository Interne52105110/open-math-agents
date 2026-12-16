import OMAStatements.S_mo_180096
import Mathlib

/-!
Evaluation translates tensor compatibility into the internal Hom equation.
Conversely sections recover naturality, and currying recovers tensor compatibility.
-/

open OMA.S_mo_180096 in
theorem OMA.solution : type_of% @OMA.S_mo_180096.main := by
  intro I R _ V _ _ D g
  constructor
  · rintro ⟨hu, hn, ht⟩
    constructor
    · intro i s hs
      rw [hn _ _ s hs, hu]
    · intro i j h v
      obtain ⟨e, he, hval⟩ := D.eval i j
      rw [← hval, ← hval, hn _ _ e he, ht]
  · rintro ⟨hs, he⟩
    have hn : ∀ i j (f : V i →ₗ[R] V j), D.arrow i j f → ∀ v, g j (f v) = f (g i v) := by
      intro i j f hf v
      obtain ⟨s, ha, hr⟩ := D.sectionOf i j f hf
      have h := he i j (s (D.eps 1)) v
      rw [hs _ s ha, hr] at h
      exact h.symm
    refine ⟨?_, hn, ?_⟩
    · obtain ⟨s, ha, hv⟩ := D.identitySection
      simpa only [hv] using hs _ s ha
    · intro i j v w
      obtain ⟨c, hc, hval⟩ := D.curry i j
      rw [← hval, ← hval, ← he, hn _ _ c hc]
