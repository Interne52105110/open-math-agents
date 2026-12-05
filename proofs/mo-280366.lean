import OMAStatements.S_mo_280366
import Mathlib

/-!
The statement fails for the integers with the identity map and the Dirac measure at `0`, which is
ergodic since every set has measure `0` or `1`. A closed subset `X` of the compact space
`ℤ → Fin k` is compact, so a continuous surjection from `X` onto the integers would make the
integers compact, which they are not.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280366.main) := by
  intro h
  have herg : Ergodic (MeasurableEquiv.refl ℤ) (MeasureTheory.Measure.dirac (0 : ℤ)) := by
    refine ⟨MeasureTheory.MeasurePreserving.id _, ⟨fun s _ _ => ?_⟩⟩
    rw [Filter.eventuallyConst_set, MeasureTheory.ae_dirac_eq]
    simp only [Filter.eventually_pure]
    exact em _
  obtain ⟨_, X, hX, _, _, φ, -, -, hφ, hsurj, -⟩ :=
    h ℤ (MeasureTheory.Measure.dirac 0) (MeasurableEquiv.refl ℤ) herg
  have hc : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  have hr : IsCompact (Set.range φ) := isCompact_range hφ
  rw [hsurj.range_eq] at hr
  exact noncompact_univ ℤ hr
