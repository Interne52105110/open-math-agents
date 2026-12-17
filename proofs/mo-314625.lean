import OMAStatements.S_mo_314625
import Mathlib

/-!
Modify each constant at the point with that coordinate. The coordinate function itself cannot be almost everywhere constant because singletons are null, whereas every function on the spectrum is constant.
-/

open MeasureTheory OMA.S_mo_314625 in
theorem OMA.solution : type_of% @OMA.S_mo_314625.main := by
  classical
  have hprob : IsProbabilityMeasure leb := lebProbability
  let u : Interval → ℝ := fun x => (x : BorelInterval).val
  have hu : Function.Injective u := fun _ _ h => Subtype.ext h
  have hm : Measurable u := by
    intro s hs
    exact (measurable_subtype_coe hs).nullMeasurableSet
  have hn : NullSingletonClass leb := by
    constructor
    intro y
    let x : BorelInterval := y
    change (Measure.comap (Subtype.val : BorelInterval → ℝ) volume) {x} = 0
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    simp
  have hi : Isometry onInterval := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    unfold onInterval
    rw [Lp.norm_const _ _ _ (by simp)]
    simp
  have hI (c : ℝ) : (onInterval c : Interval → ℝ) =ᵐ[leb] (fun _ => c) :=
    Lp.coeFn_const _ _ _
  have hS (c : ℝ) : (onSpectrum c : PUnit.{1} → ℝ) =ᵐ[mass] (fun _ => c) :=
    Lp.coeFn_const _ _ _
  refine ⟨hi, hi.isClosedEmbedding.isClosed_range, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro χ
    exact AlgHom.ext fun z => χ.commutes z
  · let r := fun (c : ℝ) (x : Interval) => if u x = c then c + 1 else c
    have hr (c : ℝ) : r c =ᵐ[leb] (fun _ => c) := by
      by_cases h : ∃ x, u x = c
      · obtain ⟨x, rfl⟩ := h
        filter_upwards [leb.ae_ne x] with y hy
        exact if_neg (fun e => hy (hu e))
      · exact Filter.Eventually.of_forall fun x => if_neg (fun e => h ⟨x, e⟩)
    refine ⟨r, fun c => ⟨?_, (hr c).trans (hI c).symm⟩, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
        measurable_const measurable_const
    · intro x y h
      exact ⟨u x, by simp [r, hu.eq_iff, Ne.symm h]⟩
    · intro c
      rw [integral_congr_ae (hr c), integral_congr_ae (hS c)]
      simp
  · rintro ⟨e, he⟩
    have hp : MemLp u ⊤ leb := memLp_of_bounded (μ := leb) (f := u) (a := 0) (b := 1)
      (Filter.Eventually.of_forall fun x : Interval => (x : BorelInterval).property)
      hm.aestronglyMeasurable _
    let v := hp.toLp u
    let c := e v PUnit.unit
    have hv : v = onInterval c := by
      apply e.injective
      rw [he]
      apply Lp.ext
      exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall
        (fun x => show e v x = c from congrArg (⇑(e v)) (Subsingleton.elim x PUnit.unit)))
        (hS c).symm
    have ha : u =ᵐ[leb] (fun _ => c) := by
      have hh : (v : Interval → ℝ) =ᵐ[leb] u := hp.coeFn_toLp
      rw [hv] at hh
      exact hh.symm.trans (hI c)
    obtain ⟨x, hx⟩ := ha.exists
    obtain ⟨y, hy, hne⟩ := (ha.and (leb.ae_ne x)).exists
    exact hne (hu (hy.trans hx.symm))
