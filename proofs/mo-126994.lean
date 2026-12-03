import OMAStatements.S_mo_126994
import Mathlib

/-!
Counterexample: X = Bool, Y = Unit, f constant. Both Dirac masses on Bool push forward to the
Dirac mass at the point of Unit. A left adjoint L would give L ν below both Dirac masses, hence
L ν = 0, hence ν ≤ map f 0 = 0. A right adjoint R would give R ν above both Dirac masses, so
R ν has total mass at least 2, while map f (R ν) ≤ ν has total mass at most 1.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_126994.main := by
  intro h
  have hf : Measurable (fun _ : Bool => ()) := measurable_const
  have hmap : ∀ b : Bool, Measure.map (fun _ : Bool => ()) (Measure.dirac b) = Measure.dirac () :=
    fun b => Measure.map_dirac' hf b
  have dt : Measure.dirac true {true} = 1 := Measure.dirac_apply_of_mem rfl
  have df : Measure.dirac false {false} = 1 := Measure.dirac_apply_of_mem rfl
  have dtf : Measure.dirac true {false} = 0 := by
    rw [Measure.dirac_apply]
    simp
  have dft : Measure.dirac false {true} = 0 := by
    rw [Measure.dirac_apply]
    simp
  have hu : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b
    cases b <;> simp
  have hdisj : Disjoint ({true} : Set Bool) {false} := Set.disjoint_singleton.mpr (by decide)
  rcases h Bool Unit (fun _ => ()) hf with ⟨L, hL⟩ | ⟨R, hR⟩
  · have h1 : L (Measure.dirac ()) ≤ Measure.dirac true := (hL _ _).2 (hmap true).ge
    have h2 : L (Measure.dirac ()) ≤ Measure.dirac false := (hL _ _).2 (hmap false).ge
    have e1 : L (Measure.dirac ()) {true} = 0 := le_antisymm ((h2 {true}).trans dft.le) (zero_le)
    have e2 : L (Measure.dirac ()) {false} = 0 := le_antisymm ((h1 {false}).trans dtf.le) (zero_le)
    have hz : L (Measure.dirac ()) = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      apply le_antisymm _ zero_le
      calc L (Measure.dirac ()) Set.univ
          ≤ L (Measure.dirac ()) {true} + L (Measure.dirac ()) {false} := by
            rw [hu]
            exact measure_union_le _ _
        _ = 0 := by rw [e1, e2, add_zero]
    have h3 : Measure.dirac () ≤ Measure.map (fun _ : Bool => ()) 0 :=
      (hL _ _).1 (by rw [hz])
    rw [Measure.map_zero] at h3
    have h4 := h3 Set.univ
    simp at h4
  · have h1 : Measure.dirac true ≤ R (Measure.dirac ()) := (hR _ _).1 (hmap true).le
    have h2 : Measure.dirac false ≤ R (Measure.dirac ()) := (hR _ _).1 (hmap false).le
    have h3 : Measure.map (fun _ : Bool => ()) (R (Measure.dirac ())) ≤ Measure.dirac () :=
      hR.l_u_le _
    have h4 := h3 Set.univ
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
      Measure.dirac_apply_of_mem (Set.mem_univ ())] at h4
    have h5 : R (Measure.dirac ()) {true} + R (Measure.dirac ()) {false}
        ≤ R (Measure.dirac ()) Set.univ := by
      rw [hu, measure_union hdisj (measurableSet_singleton false)]
    have h6 : (1 : ENNReal) + 1 ≤ 1 := by
      calc (1 : ENNReal) + 1 = Measure.dirac true {true} + Measure.dirac false {false} := by
            rw [dt, df]
        _ ≤ R (Measure.dirac ()) {true} + R (Measure.dirac ()) {false} :=
            add_le_add (h1 {true}) (h2 {false})
        _ ≤ 1 := h5.trans h4
    rw [one_add_one_eq_two] at h6
    exact (not_le.mpr ENNReal.one_lt_two) h6
