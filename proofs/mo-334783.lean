import OMAStatements.S_mo_334783
import Mathlib

/-!
The two pullbacks of the ideal agree by functoriality. Lift a test map
first to the blowup and then to its fiber using its residue field map.
Uniqueness follows from uniqueness on the blowup and monicity of the fiber inclusion.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_334783 in
theorem OMA.solution : type_of% @OMA.S_mo_334783.main := by
  intro T s _ n I _ _ Y b hb p
  have fac (t : T) : fiberMap b p t ≫ p.fiberι t = (b ≫ p).fiberι t ≫ b :=
    pullback.lift_fst _ _ _
  have eq (t : T) : (I.comap (p.fiberι t)).comap (fiberMap b p t) =
      (I.comap b).comap ((b ≫ p).fiberι t) := by
    rw [← I.comap_comp, fac, I.comap_comp]
  constructor
  · intro h t
    refine ⟨by rw [eq]; exact h t, ?_⟩
    intro W g hg
    rw [← I.comap_comp] at hg
    obtain ⟨l, hl, hu⟩ := hb.2 W (g ≫ p.fiberι t) hg
    have hc : l ≫ b ≫ p = (g ≫ p.fiberToSpecResidueField t) ≫ T.fromSpecResidueField t := by
      rw [← Category.assoc, hl, Category.assoc, p.fiber_fac, Category.assoc]
    let m : W ⟶ (b ≫ p).fiber t := pullback.lift l (g ≫ p.fiberToSpecResidueField t) hc
    have hm : m ≫ (b ≫ p).fiberι t = l := pullback.lift_fst _ _ _
    refine ⟨m, ?_, ?_⟩
    · change m ≫ fiberMap b p t = g
      rw [← cancel_mono (p.fiberι t), Category.assoc, fac, ← Category.assoc, hm, hl]
    · intro k hk
      rw [← cancel_mono ((b ≫ p).fiberι t), hm]
      apply hu
      rw [Category.assoc, ← fac, ← Category.assoc, hk]
  · intro h t
    rw [← eq]
    exact (h t).1
