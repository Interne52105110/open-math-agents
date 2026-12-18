import OMAStatements.S_mo_227611
import Mathlib

/-!
Choose a representative of each rational coset. Encode the rational offset
by a natural number. Its level sets have no measurable subset of positive
measure by Steinhaus. Thus the squared error against zero integrates to
zero on every compact set under the convention for undefined integrals.
-/

open MeasureTheory Filter Topology OMA.S_mo_227611 in
open scoped Pointwise in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227611.main) := by
  classical
  intro H
  let X := Fin 1 → ℝ
  let Y := Fin 1 → ℂ
  let C (x : ℝ) := {y : ℝ | ∃ q : ℚ, x - y = q}
  have hc (x : ℝ) : (C x).Nonempty := ⟨x, 0, by simp⟩
  let R (S : Set ℝ) := if h : S.Nonempty then h.choose else 0
  let r (x : ℝ) := R (C x)
  have hr (x : ℝ) : ∃ q : ℚ, x - r x = q := by
    change R (C x) ∈ C x
    rw [show R (C x) = (hc x).choose from dif_pos (hc x)]
    exact (hc x).choose_spec
  choose q hq using hr
  let d (x : X) := Encodable.encode (q (x 0))
  let v (x : X) : Y := fun _ => (d x : ℂ)
  let f (x : X) := ‖(0 : Y) - v x‖ ^ 2
  have hf (x : X) : f x = (d x : ℝ) ^ 2 := by
    simp [f, v, Y]
  have bad (K : Set X) (hK : MeasurableSet K)
      (hm : AEStronglyMeasurable f (volume.restrict K)) : volume K = 0 := by
    let A (n : ℕ) := {x : X | f x = (n : ℝ) ^ 2} ∩ K
    have hn (n : ℕ) : volume (A n) = 0 := by
      have ha : NullMeasurableSet (A n) volume :=
        (nullMeasurableSet_restrict hK.nullMeasurableSet).mp
          (hm.nullMeasurableSet_eq_fun aestronglyMeasurable_const)
      obtain ⟨T, ht, htm, he⟩ := ha.exists_measurable_subset_ae_eq
      rw [← measure_congr he]
      by_contra hpos
      have hs := Measure.sub_mem_nhds_zero_of_addHaar_pos volume T htm (pos_of_ne_zero hpos)
      have hcont : Continuous (fun t : ℝ => fun _ : Fin 1 => t) :=
        continuous_pi fun _ => continuous_id
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
        ((hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds hs)
      obtain ⟨a, ha0, hae⟩ := exists_rat_btwn hε
      have hmem : (fun _ : Fin 1 => (a : ℝ)) ∈ T - T :=
        hb (show (a : ℝ) ∈ Metric.ball 0 ε by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha0]; exact hae)
      obtain ⟨x, hx, y, hy, hxy⟩ := hmem
      have e : x 0 - y 0 = (a : ℝ) := congrFun hxy 0
      have hd (z : X) (hz : z ∈ T) : d z = n := by
        have h : f z = (n : ℝ) ^ 2 := (ht hz).1
        rw [hf] at h
        have h' : (d z : ℝ) = n := by nlinarith
        exact_mod_cast h'
      have eq : q (x 0) = q (y 0) := Encodable.encode_injective ((hd x hx).trans (hd y hy).symm)
      have ec : C (x 0) = C (y 0) := by
        ext z
        constructor
        · rintro ⟨b, h⟩
          exact ⟨b - a, by push_cast; linarith⟩
        · rintro ⟨b, h⟩
          exact ⟨b + a, by push_cast; linarith⟩
      have er : r (x 0) = r (y 0) := by
        exact congrArg R ec
      have ex := hq (x 0)
      rw [eq, er] at ex
      linarith [hq (y 0)]
    exact measure_mono_null (show K ⊆ ⋃ n, A n from fun x hx =>
      Set.mem_iUnion.mpr ⟨d x, hf x, hx⟩) (measure_iUnion_null hn)
  have hz (K : Set X) (hK : IsCompact K) : ∫ x in K, f x = 0 := by
    by_cases hi : Integrable f (volume.restrict K)
    · rw [Measure.restrict_eq_zero.mpr (bad K hK.measurableSet hi.aestronglyMeasurable)]
      simp
    exact integral_undef hi
  have hp : IsSymbol (n := 1) (k := 1) 0 (fun _ _ => 0) := by
    refine ⟨contDiff_const, fun a b => ⟨0, le_rfl, ?_⟩⟩
    simp
  obtain ⟨w, hw, he⟩ := H 1 1 0 0 _ hp Set.univ isOpen_univ 0 v (fun _ => 0)
    (by
      intro ε hε
      exact ⟨0, fun i _ j _ => by simpa [sobolevNormSq, fourierHat] using hε⟩)
    (by intro K _; simp)
    (by
      intro K hK
      have h := hz K hK
      unfold f at h
      simp only [psido, zero_apply, smul_zero, integral_zero]
      exact Tendsto.congr (f₁ := fun _ => (0 : ℝ)) (fun _ => h.symm) tendsto_const_nhds)
    ⟨0, contDiffOn_const, Eventually.of_forall fun _ => rfl⟩
  rw [Measure.restrict_univ] at he
  have hc' : Continuous (fun x => ‖(0 : Y) - w x‖ ^ 2) :=
    (continuous_const.sub (continuousOn_univ.mp hw.continuousOn)).norm.pow 2
  have hm : AEStronglyMeasurable f volume := hc'.aestronglyMeasurable.congr
    (he.mono fun x h => by simp [f, h])
  exact (NeZero.ne (volume (Set.univ : Set X)) (bad Set.univ MeasurableSet.univ hm.restrict))
