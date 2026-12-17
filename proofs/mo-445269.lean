import OMAStatements.S_mo_445269
import Mathlib

/-!
Apply the GP divergence theorem on the unit box. Each face difference integrates to its constant jump. Replace exceptional values by a point of C so partition sums are convex combinations and use closedness.
-/

open BoxIntegral BoxIntegral.IntegrationParams MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_445269.main := by
  classical
  intro E _ _ _ n C hne hclosed hconv f D S Δ hs hf hd hj hc
  let I : Box (Fin (n + 1)) := ⟨0, 1, fun _ => zero_lt_one⟩
  have H := hasIntegral_GP_divergence_of_forall_hasDerivWithinAt I f D
    (S ∩ I.Icc) (hs.mono Set.inter_subset_left) (fun x hx => hf x hx.2)
    (fun x hx => hd x ⟨hx.1, fun h => hx.2 ⟨h, hx.1⟩⟩)
  let d := fun x => ∑ i, D x (Pi.single i 1) i
  have H' : HasIntegral I GP d BoxAdditiveMap.volume (∑ i, Δ i) := by
    refine Eq.mp (congrArg (HasIntegral I GP d BoxAdditiveMap.volume) ?_) H
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi (a : ℝ) (ha : a ∈ Set.Icc (I.lower i) (I.upper i)) :
        Integrable (I.face i) GP (fun x => f (i.insertNth a x) i) BoxAdditiveMap.volume :=
      integrable_of_continuousOn GP (Box.continuousOn_face_Icc
        (I := I) ((continuous_apply i).comp_continuousOn hf) ha) MeasureTheory.volume
    rw [← integral_sub (hi _ (Set.right_mem_Icc.mpr (I.lower_le_upper i)))
      (hi _ (Set.left_mem_Icc.mpr (I.lower_le_upper i)))]
    apply HasIntegral.integral_eq
    refine (hasIntegral_congr (I.face i) GP (vol₂ := BoxAdditiveMap.volume) (f₂ := fun _ => Δ i) (fun y hy => hj i y hy)
      (fun _ _ => rfl) _).mpr ?_
    have hvol : BoxAdditiveMap.volume (I.face i) (Δ i) = Δ i := by
      simp [BoxAdditiveMap.volume_apply, I, Box.face]
    have hconst : HasIntegral (I.face i) GP (fun _ => Δ i) BoxAdditiveMap.volume
        (BoxAdditiveMap.volume (I.face i) (Δ i)) := hasIntegral_const _
    rw [hvol] at hconst
    exact hconst
  obtain ⟨c, hmem⟩ := hne
  let g := fun x => if x ∈ S then c else d x
  have hg : HasIntegral I GP g BoxAdditiveMap.volume (∑ i, Δ i) := by
    refine HasIntegral.congr_ae (μ := MeasureTheory.volume) (I := I) (l := GP)
      (f := d) (g := g) H' ?_ rfl
    filter_upwards [MeasureTheory.ae_restrict_of_ae
      (MeasureTheory.ae_iff.mpr (by simpa using hs.measure_zero MeasureTheory.volume) :
        ∀ᵐ x ∂MeasureTheory.volume, x ∉ S)] with x hx
    simp [g, hx]
  apply hclosed.mem_of_tendsto hg.tendsto
  filter_upwards [GP.eventually_isPartition I] with π hp
  let v := (MeasureTheory.volume : MeasureTheory.Measure (Fin (n + 1) → ℝ)).toBoxAdditive
  have hv : ∑ J ∈ π.boxes, v J = 1 := by
    rw [v.sum_partition_boxes (π := π.toPrepartition) le_top hp]
    unfold v
    rw [Box.volume_apply]
    simp [I]
  change (∑ J ∈ π.boxes, v J • g (π.tag J)) ∈ C
  refine hconv.sum_mem (fun J _ => ?_) hv (fun J _ => ?_)
  · exact MeasureTheory.measureReal_nonneg
  · unfold g
    split
    · exact hmem
    · exact hc _ ⟨π.tag_mem_Icc J, by assumption⟩
