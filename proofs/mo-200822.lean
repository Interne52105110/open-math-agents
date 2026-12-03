import OMAStatements.S_mo_200822
import Mathlib

/-!
The outer measure of a set under the uniform distribution on a finite set s is the number of
elements of s in the set divided by the size of s (PMF.toOuterMeasure_uniformOfFinset_apply).
The quotient is positive iff the numerator is nonzero, i.e. iff some proper coloring agrees
with h on d.
-/

open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_200822.main := by
  intro m n q hn d h
  have hp : (PMF.uniformOfFinset (OMA.S_mo_200822.colorings m n q) hn).toOuterMeasure
        {c | OMA.S_mo_200822.agrees d h c} =
      (((OMA.S_mo_200822.colorings m n q).filter (OMA.S_mo_200822.agrees d h)).card : ℝ≥0∞) /
        ((OMA.S_mo_200822.colorings m n q).card : ℝ≥0∞) := by
    rw [PMF.toOuterMeasure_uniformOfFinset_apply]
    congr 3
    ext x
    simp only [Finset.mem_filter, Set.mem_ofPred_eq]
  refine ⟨hp, ?_⟩
  rw [hp, ENNReal.div_pos_iff, Nat.cast_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨⟨c, hc, hag⟩, -⟩
    exact ⟨c, (Finset.mem_filter.mp hc).2, hag⟩
  · rintro ⟨c, hc, hag⟩
    exact ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, hag⟩, ENNReal.natCast_ne_top _⟩
