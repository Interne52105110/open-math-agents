import OMAStatements.S_mo_383430
import Mathlib

/-!
Unfold both stabilizers to linear equations. Compact implies holomorphic directly; conversely,
adding the two holomorphic equations gives `2 D u = 0`, and `J` is injective since `J^2 = -1`.
With the compatibility of the pairings, `b₁ (D u) (D u) = - b₀ u (E (D v))`, which vanishes when
`⁅f, v⁆ = 0`, and positivity gives `D u = 0`. The last identity uses `D f = 0`, Leibniz and the
equivariance of `J`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_383430.main := by
  intro L T _ _ _ _ A hDf
  have hC : ∀ u : L, u ∈ OMA.S_mo_383430.compactStab A ↔ A.D u = 0 := fun _ => LinearMap.mem_ker
  have hH : ∀ p : L × L, p ∈ OMA.S_mo_383430.holomorphicStab A ↔
      A.D p.1 + A.J (A.D p.2) = 0 := by
    intro p
    show p ∈ LinearMap.ker _ ↔ _
    rw [LinearMap.mem_ker]
    rfl
  have hJ0 : ∀ a : T, A.J a = 0 → a = 0 := by
    intro a h
    have h2 := A.complex a
    rw [h, map_zero] at h2
    exact neg_eq_zero.mp h2.symm
  have hDbr : ∀ u : L, A.D ⁅A.f, u⁆ = A.act A.f (A.D u) := by
    intro u
    rw [A.leibniz, hDf, map_zero, sub_zero]
  refine ⟨fun p => ?_, fun b₀ b₁ _ hdef hcompat => ⟨fun p => ?_, fun p hp => ?_⟩⟩
  · rw [hC, hC, hH, hH]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [h1, h2, map_zero, add_zero]
      · show A.D p.1 + A.J (A.D (-p.2)) = 0
        rw [map_neg, h1, h2, neg_zero, map_zero, add_zero]
    · rintro ⟨h1, h2⟩
      change A.D p.1 + A.J (A.D (-p.2)) = 0 at h2
      rw [map_neg, map_neg] at h2
      have e : A.D p.1 + A.D p.1 = 0 := by
        calc A.D p.1 + A.D p.1
            = (A.D p.1 + A.J (A.D p.2)) + (A.D p.1 + -A.J (A.D p.2)) := by abel
          _ = 0 := by rw [h1, h2, add_zero]
      have hD1 : A.D p.1 = 0 := by
        rw [← two_smul ℝ] at e
        exact (smul_eq_zero.mp e).resolve_left two_ne_zero
      refine ⟨hD1, hJ0 _ ?_⟩
      rw [hD1, zero_add] at h1
      exact h1
  · rw [hC, hC, hH]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1, h2, map_zero, add_zero], ?_, ?_⟩
      · rw [← A.curvature, h1, map_zero]
      · rw [← A.curvature, h2, map_zero]
    · rintro ⟨h, -, hf2⟩
      have hE2 : A.E (A.D p.2) = 0 := by
        rw [A.curvature]
        exact hf2
      have hJ : A.J (A.D p.2) = -A.D p.1 := eq_neg_of_add_eq_zero_right h
      have h0 : b₁ (A.D p.1) (A.D p.1) = 0 := by
        have h3 := hcompat p.1 (A.D p.2)
        rw [hJ, hE2, map_zero, map_neg] at h3
        exact neg_eq_zero.mp h3
      have hD1 := hdef _ h0
      refine ⟨hD1, hJ0 _ ?_⟩
      rw [hJ, hD1, neg_zero]
  · rw [hH] at hp
    have hJ : A.J (A.D p.2) = -A.D p.1 := eq_neg_of_add_eq_zero_right hp
    have hJ1 : A.J (A.D p.1) = A.D p.2 := by
      have h3 := congrArg A.J hJ
      rw [A.complex, map_neg] at h3
      exact neg_inj.mp h3.symm
    refine ⟨(hH _).mpr ?_, ?_⟩
    · show A.D (-⁅A.f, p.2⁆) + A.J (A.D ⁅A.f, p.1⁆) = 0
      rw [map_neg, hDbr, hDbr, ← A.equivariant, hJ1, neg_add_cancel]
    · have e1 : b₀ p.1 (-⁅A.f, p.2⁆) = b₁ (A.D p.1) (A.D p.1) := by
        rw [map_neg, ← A.curvature, ← hcompat, hJ, map_neg, neg_neg]
      have e2 : b₀ p.2 ⁅A.f, p.1⁆ = b₁ (A.D p.2) (A.D p.2) := by
        rw [← A.curvature, ← hcompat, hJ1]
      rw [e1, e2]
