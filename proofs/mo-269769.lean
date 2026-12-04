import OMAStatements.S_mo_269769
import Mathlib

/-!
(→) Separate the point 0 from the closed convex set closure (A - B) by Hahn-Banach, getting g and u > 0
with u < g a - g b; take f = -g, ε = u and c the supremum of f over A.
(←) The closed half-space f ≤ -ε contains A - B, hence its closure, but not 0.
-/

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_269769.main := by
  intro E _ _ _ A B hA hB hAne hBne
  constructor
  · intro h
    obtain ⟨g, u, hgu, hg⟩ :=
      geometric_hahn_banach_point_closed (hA.sub hB).closure isClosed_closure h
    rw [map_zero] at hgu
    have key : ∀ a ∈ A, ∀ b ∈ B, u < g a - g b := fun a ha b hb => by
      have := hg (a - b) (subset_closure (Set.sub_mem_sub ha hb))
      rwa [map_sub] at this
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨b0, hb0⟩ := hBne
    have hbdd : BddAbove ((-g) '' A) := ⟨-g b0 - u, by
      rintro _ ⟨a, ha, rfl⟩
      have := key a ha b0 hb0
      rw [neg_apply]
      linarith⟩
    refine ⟨-g, sSup ((-g) '' A), u, ?_, hgu, ?_, ?_⟩
    · intro h0
      have h1 := key a0 ha0 b0 hb0
      have h2 : (-g) a0 = (-g) b0 := by rw [h0, zero_apply, zero_apply]
      rw [neg_apply, neg_apply] at h2
      linarith
    · intro a ha
      exact le_csSup hbdd ⟨a, ha, rfl⟩
    · intro b hb
      have : sSup ((-g) '' A) ≤ (-g) b - u := csSup_le ⟨_, a0, ha0, rfl⟩ (by
        rintro _ ⟨a, ha, rfl⟩
        have := key a ha b hb
        rw [neg_apply, neg_apply]
        linarith)
      linarith
  · rintro ⟨f, c, ε, -, hε, hfA, hfB⟩ h0
    have hsub : A - B ⊆ {x | f x ≤ -ε} := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      show f (a - b) ≤ -ε
      have h1 := hfA a ha
      have h2 := hfB b hb
      rw [map_sub]
      linarith
    have h' : f 0 ≤ -ε := closure_minimal hsub (isClosed_le f.continuous continuous_const) h0
    rw [map_zero] at h'
    linarith
