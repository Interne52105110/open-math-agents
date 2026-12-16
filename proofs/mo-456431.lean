import OMAStatements.S_mo_456431
import Mathlib

/-!
Rotate a long box away from a shared face. An isometric copy of a planar ball
certifies positive area. A diagonal translation leaves only one corner in common.
-/

open OMA.S_mo_456431 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_456431.main := by
  let A : Box := ⟨0,2,1,1,by norm_num,false⟩
  let B : Box := ⟨0,2,1,1,by norm_num,true⟩
  let C : Box := ⟨(3,0,0),1,1,1,by norm_num,false⟩
  let E : Box := ⟨(4,2,2),2,1,1,by norm_num,false⟩
  refine ⟨⟨A,B,C,?_,?_,?_⟩,⟨A,E,⟨(2,1,1),by norm_num [surface,A,E]⟩,?_⟩⟩
  · unfold data
    congr 2
    funext v w
    simp [squaredDist,vertex,A,B]
    ring
  · rw [Set.disjoint_left]
    rintro ⟨x,y,z⟩ h k
    norm_num [surface,B,C,abs_le] at h k
    linarith [h.1.2,k.1.1]
  · let f : ℝ × ℝ → Point := fun p => (2,p)
    have hf : Isometry f := by
      apply Isometry.of_dist_eq
      intro p q
      simp [f,Prod.dist_eq]
    have sub : f '' Metric.ball 0 1 ⊆ surface A ∩ surface C := by
      rintro _ ⟨⟨y,z⟩,h,rfl⟩
      simp [Metric.mem_ball] at h
      norm_num [f,surface,A,C,h.1.le,h.2.le]
    apply lt_of_lt_of_le _ (measure_mono sub)
    rw [hf.hausdorffMeasure_image (Or.inl (by norm_num)), hausdorffMeasure_prod_real]
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  · have sub : surface A ∩ surface E ⊆ {(2,1,1)} := by
      rintro ⟨x,y,z⟩ ⟨h,k⟩
      norm_num [surface,A,E,abs_le] at h k
      simp only [Set.mem_singleton_iff,Prod.mk.injEq]
      exact ⟨by linarith [h.1.2,k.1.1],by linarith [h.2.1.2,k.2.1.1],
        by linarith [h.2.2.1.2,k.2.2.1.1]⟩
    have := Measure.nullSingletonClass_hausdorff Point (show (0:ℝ) < 2 by norm_num)
    exact measure_mono_null sub (measure_singleton _)
