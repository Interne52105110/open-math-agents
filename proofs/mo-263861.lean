import OMAStatements.S_mo_263861
import Mathlib

/-!
For k = 0 the product measure over the empty index type is a Dirac mass, so the volume
of the set is 1 or 0 according to dist p q <= L. For k + 1, the path length is
continuous, so the set is closed hence measurable; splitting off the first waypoint with
the measure-preserving equivalence piFinSuccAbove at 0 and applying Measure.prod_apply
gives the integral over the first waypoint x of the volume of its slice, and that slice
is exactly the set of k-hop paths from x of length at most L - dist p x.
-/

open MeasureTheory OMA.S_mo_263861 in
theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  have hcont : ∀ (k : ℕ) (q : Plane),
      Continuous (fun z : Plane × (Fin k → Plane) => pathLength k z.1 q z.2) := by
    intro k
    induction k with
    | zero =>
      intro q
      exact continuous_fst.dist continuous_const
    | succ k ih =>
      intro q
      have h0 : Continuous (fun z : Plane × (Fin (k + 1) → Plane) => z.2 0) :=
        (continuous_apply 0).comp continuous_snd
      exact (continuous_fst.dist h0).add ((ih q).comp
        (h0.prodMk (continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd)))
  refine ⟨fun p q L => ?_, fun k p q L => ?_⟩
  · show (volume : Measure (Fin 0 → Plane)) {xs | dist p q ≤ L} = _
    rw [volume_pi, Measure.pi_of_empty]
    split_ifs with h <;> simp [h]
  · have hS : MeasurableSet {xs : Fin (k + 1) → Plane | pathLength (k + 1) p q xs ≤ L} :=
      (isClosed_le ((hcont (k + 1) q).comp (continuous_const.prodMk continuous_id))
        continuous_const).measurableSet
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure Plane)) 0
    have h1 := (MeasurePreserving.symm _ hmp).measure_preimage hS.nullMeasurableSet
    rw [Measure.prod_apply
      (hS.preimage (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0).symm.measurable)]
      at h1
    refine h1.symm.trans ?_
    refine lintegral_congr fun x => ?_
    refine congrArg (fun s => (volume : Measure (Fin k → Plane)) s) (Set.ext fun ys => ?_)
    show pathLength (k + 1) p q (@Fin.insertNth k (fun _ => Plane) 0 x ys) ≤ L ↔
      pathLength k x q ys ≤ L - dist p x
    rw [Fin.insertNth_zero']
    simp only [pathLength, Fin.cons_zero, Fin.cons_succ]
    constructor <;> intro h <;> linarith
