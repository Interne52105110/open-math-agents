import OMAStatements.S_mo_313581
import Mathlib

/-!
Part 1: the map from the integers to each of these localizations is injective (the submonoid is
either the nonzero divisors or trivial), so a = 0 and the whole line works.
Part 2: given such a sheaf, the germ of r 2 at 0 corresponds to 2 in the localization at the
nonzero integers, a unit, so the germ is a unit. The unit locus of a global section of a sheaf of
rings is open (it is the basic open set of the ringed space), so it contains some y with y ne 0.
There the localization is at the trivial submonoid, isomorphic to the integers, where 2 is not a
unit: contradiction.
-/

open CategoryTheory Opposite TopCat in
theorem OMA.solution : type_of% @OMA.S_mo_313581.main := by
  have hS0 : OMA.S_mo_313581.S 0 = nonZeroDivisors ℤ := by
    simp [OMA.S_mo_313581.S]
  have hSy : ∀ y : ℝ, y ≠ 0 → OMA.S_mo_313581.S y = ⊥ := by
    intro y hy
    simp [OMA.S_mo_313581.S, hy]
  refine ⟨?_, ?_⟩
  · intro x a ha
    have hM : OMA.S_mo_313581.S x ≤ nonZeroDivisors ℤ := by
      by_cases hx : x = 0
      · rw [hx, hS0]
      · rw [hSy x hx]
        exact bot_le
    have ha0 : a = 0 := by
      apply IsLocalization.injective (Localization (OMA.S_mo_313581.S x)) hM
      rw [ha, map_zero]
    refine ⟨Set.univ, isClopen_univ, Set.mem_univ x, ?_⟩
    intro y _
    rw [ha0, map_zero]
  · rintro ⟨F, r, e, he⟩
    let X : AlgebraicGeometry.RingedSpace :=
      { carrier := TopCat.of ℝ, presheaf := F.presheaf, IsSheaf := F.2 }
    have hunit : ∀ y : ℝ, IsUnit (F.presheaf.Γgerm y (r 2)) ↔
        IsUnit (algebraMap ℤ (Localization (OMA.S_mo_313581.S y)) 2) := by
      intro y
      rw [← he y 2]
      constructor
      · intro h
        exact h.map (e y)
      · intro h
        have h2 := h.map (e y).symm
        rwa [RingEquiv.symm_apply_apply] at h2
    have h0 : IsUnit (F.presheaf.Γgerm 0 (r 2)) := by
      rw [hunit 0]
      have h2 : (2 : ℤ) ∈ OMA.S_mo_313581.S 0 := by
        rw [hS0]
        exact mem_nonZeroDivisors_of_ne_zero (by norm_num)
      exact IsLocalization.map_units (Localization (OMA.S_mo_313581.S 0))
        (⟨2, h2⟩ : OMA.S_mo_313581.S 0)
    have hset : ({y : ℝ | IsUnit (F.presheaf.Γgerm y (r 2))} : Set ℝ) =
        (X.basicOpen (r 2) : Set X) := by
      ext y
      exact (X.mem_top_basicOpen (r 2) y).symm
    have hopen : IsOpen ({y : ℝ | IsUnit (F.presheaf.Γgerm y (r 2))} : Set ℝ) := by
      rw [hset]
      exact (X.basicOpen (r 2)).isOpen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hy : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hu : IsUnit (F.presheaf.Γgerm (ε / 2) (r 2)) := hball hy
    rw [hunit] at hu
    have hM : OMA.S_mo_313581.S (ε / 2) ≤ IsUnit.submonoid ℤ := by
      rw [hSy (ε / 2) (half_pos hε).ne']
      exact bot_le
    let φ := IsLocalization.atUnits ℤ (OMA.S_mo_313581.S (ε / 2))
      (S := Localization (OMA.S_mo_313581.S (ε / 2))) hM
    have h2 := hu.map φ.symm
    rw [AlgEquiv.commutes, Algebra.algebraMap_self_apply] at h2
    rcases Int.isUnit_iff.mp h2 with h | h <;> norm_num at h
