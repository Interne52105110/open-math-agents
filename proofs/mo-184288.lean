import OMAStatements.S_mo_184288
import Mathlib

/-!
Project the small subspace isometrically onto its first coordinate.
For finite extensions, project the residual after the initial projection.
The kernel of a finite rank approximant gives the required small subspace.
-/

open OMA.S_mo_184288 in
theorem OMA.solution : type_of% @OMA.S_mo_184288.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro H X _ _ _ _ _ _ Z ε hc he hz
    have small (Y : Submodule ℂ (H × X)) (hc : IsClosed (Y : Set (H × X)))
        (hs : ∀ z ∈ Y, ‖z.2‖ ≤ ‖z.1‖) :
        ∃ P : (H × X) →L[ℂ] (H × X),
          (∀ w, P (P w) = P w) ∧ (∀ w, P w ∈ Y) ∧ (∀ z ∈ Y, P z = z) ∧
          (∀ w, ‖P w‖ ≤ ‖w‖) := by
      have : CompleteSpace Y := hc.completeSpace_coe
      let f : Y →ₗᵢ[ℂ] H :=
        { toLinearMap := (LinearMap.fst ℂ H X).comp Y.subtype
          norm_map' := fun y => (max_eq_left (hs y y.property)).symm }
      let M := LinearMap.range f.toLinearMap
      have hm : IsClosed (M : Set H) := f.isometry.isClosedEmbedding.isClosed_range
      have : CompleteSpace M := hm.completeSpace_coe
      let d : Y ≃ₗᵢ[ℂ] M := f.equivRange
      let P := Y.subtypeL.comp (d.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (M.orthogonalProjectionOnto.comp (ContinuousLinearMap.fst ℂ H X)))
      have mem (w : H × X) : P w ∈ Y := (d.symm (M.orthogonalProjectionOnto w.1)).property
      have fixp (z : H × X) (hz : z ∈ Y) : P z = z := by
        let y : Y := ⟨z,hz⟩
        change (d.symm (M.orthogonalProjectionOnto (d y)) : H × X) = z
        rw [M.orthogonalProjectionOnto_mem_subspace_eq_self, d.symm_apply_apply]
      refine ⟨P,fun w => fixp _ (mem w),mem,fixp,fun w => ?_⟩
      change ‖d.symm (M.orthogonalProjectionOnto w.1)‖ ≤ ‖w‖
      rw [d.symm.norm_map]
      exact (M.norm_orthogonalProjectionOnto_apply_le w.1).trans (norm_fst_le w)
    apply small Z hc
    intro z h
    have hl := hz z h
    by_contra! hlt
    rw [Prod.norm_def,max_eq_right hlt.le] at hl
    exact (not_lt_of_ge hl) (mul_lt_of_lt_one_left (lt_of_le_of_lt (norm_nonneg _) hlt) he)
  · intro E _ _ F h
    obtain ⟨P,hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional F
    exact ⟨F.subtypeL.comp P,fun x => congrArg Subtype.val (hp (P x)),
      fun x => (P x).property,fun z hz => congrArg Subtype.val (hp ⟨z,hz⟩)⟩
  · intro E _ _
    have extend (A B : Submodule ℂ E) (ha : OMA.S_mo_184288.IsComplemented A) (hb : FiniteDimensional ℂ B) :
        OMA.S_mo_184288.IsComplemented (A ⊔ B) := by
      obtain ⟨P,hp,hm,hf⟩ := ha
      let D := ContinuousLinearMap.id ℂ E - P
      let W := B.map D.toLinearMap
      obtain ⟨Q,hq⟩ := Submodule.ClosedComplemented.of_finiteDimensional W
      let L := P + W.subtypeL.comp (Q.comp D)
      have mem (x : E) : L x ∈ A ⊔ B := by
        obtain ⟨b,hb',he⟩ := (Q (D x)).property
        change P x + (Q (D x)).val ∈ A ⊔ B
        rw [← he]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hm x))
          (Submodule.sub_mem _ (Submodule.mem_sup_right hb') (Submodule.mem_sup_left (hm b)))
      have fixp (x : E) (hx : x ∈ A ⊔ B) : L x = x := by
        have h : D x ∈ W := by
          obtain ⟨a,ha',b,hb',rfl⟩ := Submodule.mem_sup.mp hx
          refine ⟨b,hb',?_⟩
          change D b = D (a+b)
          rw [map_add, show D a = 0 from sub_eq_zero.mpr (hf a ha').symm, zero_add]
        change P x + (Q (D x)).val = x
        rw [show Q (D x) = ⟨D x,h⟩ from hq ⟨_,h⟩]
        exact add_sub_cancel _ _
      exact ⟨L,fun x => fixp _ (mem x),mem,fixp⟩
    exact extend
  · intro H₀ X _ _ _ _ _ T ε ht he
    have split (F : H₀ →L[ℂ] X) (hf : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
        ∃ B : Submodule ℂ H₀, FiniteDimensional ℂ B ∧ F.ker ⊔ B = ⊤ := by
      obtain ⟨B,hB⟩ := Submodule.exists_isCompl F.ker
      refine ⟨B,FiniteDimensional.of_injective
        (F.toLinearMap.rangeRestrict.comp B.subtype) ?_, hB.sup_eq_top⟩
      intro x y he
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply Submodule.disjoint_def.mp hB.disjoint _ _ (B.sub_mem x.property y.property)
      change F (x.val - y.val) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val he)
    obtain ⟨F,hf,ha⟩ := ht ε he
    obtain ⟨B,hb,hs⟩ := split F hf
    refine ⟨F.ker,B,F.isClosed_ker,hb,hs,fun u hu => ?_⟩
    simpa [show F u = 0 from hu] using ha u
  · intro H H₀ X _ _ _ _ _ _ _ _ _ Z e hc ht
    have small (Y : Submodule ℂ (H × X)) (hc : IsClosed (Y : Set (H × X)))
        (hs : ∀ z ∈ Y, ‖z.2‖ ≤ ‖z.1‖) :
        ∃ P : (H × X) →L[ℂ] (H × X),
          (∀ w, P (P w) = P w) ∧ (∀ w, P w ∈ Y) ∧ (∀ z ∈ Y, P z = z) ∧
          (∀ w, ‖P w‖ ≤ ‖w‖) := by
      have : CompleteSpace Y := hc.completeSpace_coe
      let f : Y →ₗᵢ[ℂ] H :=
        { toLinearMap := (LinearMap.fst ℂ H X).comp Y.subtype
          norm_map' := fun y => (max_eq_left (hs y y.property)).symm }
      let M := LinearMap.range f.toLinearMap
      have hm : IsClosed (M : Set H) := f.isometry.isClosedEmbedding.isClosed_range
      have : CompleteSpace M := hm.completeSpace_coe
      let d : Y ≃ₗᵢ[ℂ] M := f.equivRange
      let P := Y.subtypeL.comp (d.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (M.orthogonalProjectionOnto.comp (ContinuousLinearMap.fst ℂ H X)))
      have mem (w : H × X) : P w ∈ Y := (d.symm (M.orthogonalProjectionOnto w.1)).property
      have fixp (z : H × X) (hz : z ∈ Y) : P z = z := by
        let y : Y := ⟨z,hz⟩
        change (d.symm (M.orthogonalProjectionOnto (d y)) : H × X) = z
        rw [M.orthogonalProjectionOnto_mem_subspace_eq_self, d.symm_apply_apply]
      refine ⟨P,fun w => fixp _ (mem w),mem,fixp,fun w => ?_⟩
      change ‖d.symm (M.orthogonalProjectionOnto w.1)‖ ≤ ‖w‖
      rw [d.symm.norm_map]
      exact (M.norm_orthogonalProjectionOnto_apply_le w.1).trans (norm_fst_le w)
    have split (F : H₀ →L[ℂ] X) (hf : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
        ∃ B : Submodule ℂ H₀, FiniteDimensional ℂ B ∧ F.ker ⊔ B = ⊤ := by
      obtain ⟨B,hB⟩ := Submodule.exists_isCompl F.ker
      refine ⟨B,FiniteDimensional.of_injective
        (F.toLinearMap.rangeRestrict.comp B.subtype) ?_, hB.sup_eq_top⟩
      intro x y he
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply Submodule.disjoint_def.mp hB.disjoint _ _ (B.sub_mem x.property y.property)
      change F (x.val - y.val) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val he)
    have extend (A B : Submodule ℂ (H × X)) (ha : OMA.S_mo_184288.IsComplemented A) (hb : FiniteDimensional ℂ B) :
        OMA.S_mo_184288.IsComplemented (A ⊔ B) := by
      obtain ⟨P,hp,hm,hf⟩ := ha
      let D := ContinuousLinearMap.id ℂ (H × X) - P
      let W := B.map D.toLinearMap
      obtain ⟨Q,hq⟩ := Submodule.ClosedComplemented.of_finiteDimensional W
      let L := P + W.subtypeL.comp (Q.comp D)
      have mem (x : (H × X)) : L x ∈ A ⊔ B := by
        obtain ⟨b,hb',he⟩ := (Q (D x)).property
        change P x + (Q (D x)).val ∈ A ⊔ B
        rw [← he]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hm x))
          (Submodule.sub_mem _ (Submodule.mem_sup_right hb') (Submodule.mem_sup_left (hm b)))
      have fixp (x : (H × X)) (hx : x ∈ A ⊔ B) : L x = x := by
        have h : D x ∈ W := by
          obtain ⟨a,ha',b,hb',rfl⟩ := Submodule.mem_sup.mp hx
          refine ⟨b,hb',?_⟩
          change D b = D (a+b)
          rw [map_add, show D a = 0 from sub_eq_zero.mpr (hf a ha').symm, zero_add]
        change P x + (Q (D x)).val = x
        rw [show Q (D x) = ⟨D x,h⟩ from hq ⟨_,h⟩]
        exact add_sub_cancel _ _
      exact ⟨L,fun x => fixp _ (mem x),mem,fixp⟩
    let C := ‖e.symm.toContinuousLinearMap‖ + 1
    have hC : 0 < C := by unfold C; positivity
    obtain ⟨F,hf,ha⟩ := ht (1 / (2*C)) (by positivity)
    obtain ⟨B,hb,hs⟩ := split F hf
    let l := Z.subtype.comp e.toLinearEquiv.toLinearMap
    have heq : F.ker.map l ⊔ B.map l = Z := by
      rw [← Submodule.map_sup,hs]
      ext z
      constructor
      · rintro ⟨u,_,rfl⟩
        exact (e u).property
      · intro hz
        exact ⟨e.symm ⟨z,hz⟩,Submodule.mem_top,congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩
    rw [← heq]
    refine extend (F.ker.map l) (B.map l) ?_ (by infer_instance)
    have hcl : IsClosed (F.ker.map l : Set (H × X)) := by
      have h := (Z.isClosedEmbedding_subtype hc).isClosedMap _ (e.toHomeomorph.isClosedMap _ F.isClosed_ker)
      rw [Set.image_image] at h
      exact h
    have hsm : ∀ z ∈ F.ker.map l, ‖z.2‖ ≤ ‖z.1‖ := by
      rintro _ ⟨u,hu,rfl⟩
      have h := ha u
      rw [show F u = 0 from hu,sub_zero] at h
      change ‖(l u).2‖ ≤ 1 / (2*C) * ‖u‖ at h
      have h' : ‖u‖ ≤ C * ‖l u‖ := by
        have h₁ := e.symm.toContinuousLinearMap.le_opNorm (e u)
        change ‖e.symm (e u)‖ ≤ _ at h₁
        rw [e.symm_apply_apply] at h₁
        exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
      by_contra! hlt
      rw [Prod.norm_def,max_eq_right hlt.le] at h'
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at h
      nlinarith [mul_pos hC (lt_of_le_of_lt (norm_nonneg _) hlt)]
    obtain ⟨P,hp,hm,hfix,_⟩ := small _ hcl hsm
    exact ⟨P,hp,hm,hfix⟩
