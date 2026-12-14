import OMAStatements.S_mo_283119
import Mathlib

/-!
Patch the two parametrices using the partition maps. Both errors split
into compact commutator and local error terms. On the closed kernel the
negative left error restricts to the identity.
-/

open OMA.S_mo_283119 in
theorem OMA.solution : type_of% @OMA.S_mo_283119.main := by
  intro E F U V W T _ _ _ _ _ _ _ _ _ _ _ _ L M N D
  rintro ⟨A, ar, al⟩ ⟨B, br, bl⟩
  let P := D.η_Z.comp (A.comp D.β_Z) + D.η_t.comp (B.comp D.β_t)
  have hr : IsCompactOperator (L.comp P - ContinuousLinearMap.id ℝ F : F → F) := by
    have hc := (((D.comm_right_Z.comp_clm (A.comp D.β_Z)).add
      ((ar.comp_clm D.β_Z).clm_comp D.η_Z')).add
      ((D.comm_right_t.comp_clm (B.comp D.β_t)).add
      ((br.comp_clm D.β_t).clm_comp D.η_t')))
    refine Eq.mpr (congrArg IsCompactOperator ?_) hc
    funext x
    have h := DFunLike.congr_fun D.partition_F x
    change D.η_Z' (D.β_Z x) + D.η_t' (D.β_t x) = x at h
    simp [P, Function.comp_def, map_sub]
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (sub_eq_zero.mpr h)
    abel
  have hl : IsCompactOperator (P.comp L - ContinuousLinearMap.id ℝ E : E → E) := by
    have hc := (((D.comm_left_Z.clm_comp (D.η_Z.comp A)).add
      ((al.comp_clm D.β_Z').clm_comp D.η_Z)).add
      ((D.comm_left_t.clm_comp (D.η_t.comp B)).add
      ((bl.comp_clm D.β_t').clm_comp D.η_t)))
    refine Eq.mpr (congrArg IsCompactOperator ?_) hc
    funext x
    have h := DFunLike.congr_fun D.partition_E x
    change D.η_Z (D.β_Z' x) + D.η_t (D.β_t' x) = x at h
    simp [P, Function.comp_def, map_sub]
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (sub_eq_zero.mpr h)
    abel
  refine ⟨⟨P, hr, hl⟩, ?_⟩
  let K := LinearMap.ker L.toLinearMap
  have hc : IsCompactOperator (fun x : K => (x : E)) := by
    refine Eq.mpr (congrArg IsCompactOperator ?_) (hl.neg.comp_clm K.subtypeL)
    funext x
    have hx : L x = 0 := x.property
    change (x : E) = -(P (L x) - x)
    simp [hx]
  apply FiniteDimensional.of_isCompactOperator_id
  exact hc.codRestrict (V := K) (fun x => x.property) L.isClosed_ker
