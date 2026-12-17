import OMAStatements.S_mo_513685
import Mathlib

/-!
Glue by height on two closed halves, including the path variables in
the continuity argument. Regular points lie strictly on one side of
the join. The category laws then follow by evaluation.
-/

open OMA.S_mo_513685 Set Manifold Filter in
theorem OMA.solution : type_of% @OMA.S_mo_513685.main := by
  intro n M _ _ _ _ _ _ f g _ _
  let idc : ∀ a : Critical (n := n) f, Hom f g a a := fun a =>
    ⟨ContinuousMap.const _ a.val, le_rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun t => le_antisymm t.2.1 t.2.2, fun _ h => (h a.property).elim⟩
  have build (a b c : Critical (n := n) f) :
      ∃ m : Hom f g a b → Hom f g b c → Hom f g a c,
        Continuous (fun p : Hom f g a b × Hom f g b c => m p.1 p.2) ∧
        (∀ x y (t : Icc (f c) (f a)) (h : f b ≤ t), (m x y).val t = x.val ⟨t,h,t.2.2⟩) ∧
        (∀ x y (t : Icc (f c) (f a)) (h : (t : ℝ) ≤ f b), (m x y).val t = y.val ⟨t,t.2.1,h⟩) := by
    let P := Hom f g a b × Hom f g b c
    let J := ↥(Icc (f c) (f a))
    let d := fun (x : Hom f g a b) (y : Hom f g b c) (t : J) =>
      if h : f b ≤ (t : ℝ) then x.val ⟨t,h,t.2.2⟩ else y.val ⟨t,t.2.1,le_of_not_ge h⟩
    have up (x y) (t : J) (h : f b ≤ (t : ℝ)) : d x y t = x.val ⟨t,h,t.2.2⟩ :=
      dif_pos h
    have lo (x y) (t : J) (h : (t : ℝ) ≤ f b) : d x y t = y.val ⟨t,t.2.1,h⟩ := by
      by_cases e : f b ≤ (t : ℝ)
      · rw [up x y t e, x.property.2.2.1 _ (le_antisymm h e),
          y.property.2.1 _ (le_antisymm h e)]
      · exact dif_neg e
    have con : Continuous (fun z : P × J => d z.1.1 z.1.2 z.2) := by
      let S : Set (P × J) := {z | f b ≤ (z.2 : ℝ)}
      let T : Set (P × J) := {z | (z.2 : ℝ) ≤ f b}
      have cover : S ∪ T = univ := Set.eq_univ_of_forall fun z => le_total (f b) (z.2 : ℝ)
      rw [← continuousOn_univ, ← cover]
      apply ContinuousOn.union_of_isClosed
      · rw [continuousOn_iff_continuous_domRestrict]
        change Continuous fun z : S => d z.val.1.1 z.val.1.2 z.val.2
        simp_rw [fun z : S => up z.val.1.1 z.val.1.2 z.val.2 z.property]
        apply Continuous.eval
        · exact continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
        · exact (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      · rw [continuousOn_iff_continuous_domRestrict]
        change Continuous fun z : T => d z.val.1.1 z.val.1.2 z.val.2
        simp_rw [fun z : T => lo z.val.1.1 z.val.1.2 z.val.2 z.property]
        apply Continuous.eval
        · exact continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
        · exact (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      · exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
      · exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    let path := fun (x : Hom f g a b) (y : Hom f g b c) =>
      (⟨d x y, con.comp (continuous_const (y := ((x,y) : P)) |>.prodMk continuous_id)⟩ :
        C(Icc (f c) (f a), M))
    have valid (x y) : IsFlowCurve f g a c (path x y) := by
      refine ⟨y.property.1.trans x.property.1, ?_, ?_, ?_, ?_⟩
      · intro t h
        exact (up x y t (x.property.1.trans h.ge : f b ≤ (t : ℝ))).trans (x.property.2.1 _ h)
      · intro t h
        exact (lo x y t (h.le.trans y.property.1 : (t : ℝ) ≤ f b)).trans (y.property.2.2.1 _ h)
      · intro t
        change f (d x y t) = _
        rcases le_total (f b) (t : ℝ) with h | h
        · rw [up x y t h]
          exact x.property.2.2.2.1 _
        · rw [lo x y t h]
          exact y.property.2.2.2.1 _
      · intro t hr
        change mfderiv _ _ f (d x y t) ≠ 0 at hr
        rcases lt_trichotomy (f b) (t : ℝ) with h | h | h
        · rw [up x y t h.le] at hr
          obtain ⟨η,v,e,w,r⟩ := x.property.2.2.2.2 ⟨t,h.le,t.2.2⟩ hr
          refine ⟨η,v,e.trans (up x y t h.le).symm, ?_, r⟩
          filter_upwards [w, Ioi_mem_nhds h] with s hs hbs
          intro hs'
          exact (hs ⟨le_of_lt hbs,hs'.2⟩).trans (up x y ⟨s,hs'⟩ (le_of_lt hbs)).symm
        · rw [up x y t h.le, x.property.2.2.1 _ h.symm] at hr
          exact (hr b.property).elim
        · rw [lo x y t h.le] at hr
          obtain ⟨η,v,e,w,r⟩ := y.property.2.2.2.2 ⟨t,t.2.1,h.le⟩ hr
          refine ⟨η,v,e.trans (lo x y t h.le).symm, ?_, r⟩
          filter_upwards [w, Iio_mem_nhds h] with s hs hsb
          intro hs'
          exact (hs ⟨hs'.1,le_of_lt hsb⟩).trans (lo x y ⟨s,hs'⟩ (le_of_lt hsb)).symm
    refine ⟨fun x y => ⟨path x y, valid x y⟩, ?_, up, lo⟩
    exact (ContinuousMap.continuous_of_continuous_uncurry
      (fun p : P => path p.1 p.2) con).subtype_mk _
  choose m hm using build
  have hc := fun a b c => (hm a b c).1
  have hu := fun a b c => (hm a b c).2.1
  have hl := fun a b c => (hm a b c).2.2
  refine ⟨⟨idc, fun {a b c} => m a b c, fun _ _ => rfl,
    fun {a b c} => hu a b c, fun {a b c} => hl a b c, ?_, ?_, ?_, hc⟩⟩
  · intro a b x
    exact Subtype.ext (ContinuousMap.ext fun t => hl _ _ _ _ _ t t.2.2)
  · intro a b x
    exact Subtype.ext (ContinuousMap.ext fun t => hu _ _ _ _ _ t t.2.1)
  · intro a b c d x y z
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rcases le_total (f b) (t : ℝ) with h | h
    · rw [hu _ _ _ _ _ t (y.property.1.trans h), hu a b d x _ t h, hu a b c x y _ h]
    · rw [hl _ _ _ _ _ t h]
      rcases le_total (f c) (t : ℝ) with k | k
      · rw [hu _ _ _ _ _ t k, hl a b c x y _ h, hu b c d y z _ k]
      · rw [hl _ _ _ _ _ t k, hl b c d y z ⟨t,t.2.1,h⟩ k]
