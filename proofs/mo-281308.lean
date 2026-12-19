import OMAStatements.S_mo_281308
import Mathlib

/-!
Only equal weights contribute to the diagonal of a filtered product. Average the group action to project onto the fixed space, then commute factors under the trace.
-/

open OMA.S_mo_281308 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_281308.main := by
  classical
  intro K I _ _ _ _ n w F J ρ hf hj hg hcomm
  let A := graded w F
  have ht (i : I) : (F * J i).trace = (A * ρ i).trace := by
    rw [← hg]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro x _
    simp only [diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro y _
    rcases lt_trichotomy (w x) (w y) with h|h|h
    · simp [A,graded,h.ne,(hj i y x h)]
    · simp [A,graded,h]
    · simp [A,graded,h.ne',hf x y h]
  have h (v) (hv : v ∈ fixedSpace ρ) : A.mulVecLin v ∈ fixedSpace ρ := by
    intro i
    obtain ⟨j,hj⟩ := hcomm i
    change ρ i *ᵥ (A *ᵥ v) = A *ᵥ v
    change ρ i * A = A * ρ j at hj
    rw [mulVec_mulVec, hj, ← mulVec_mulVec, hv j]
  have formula : LinearMap.trace K _ (A.mulVecLin.restrict h) =
      (Fintype.card I : K)⁻¹ * ∑ i, (F * J i).trace := by
    let c := (Fintype.card I : K)⁻¹
    let P : Module.End K (Fin n → K) := c • ∑ i, (ρ i).mulVecLin
    have hp (v) : P v ∈ fixedSpace ρ := by
      intro i
      change (ρ i).mulVecLin (P v) = P v
      simp only [P,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft i) _ _ fun j => by
        simp [mulVec_mulVec]
    let B := P.codRestrict (fixedSpace ρ) hp
    let L := A.mulVecLin.restrict h
    let S := (fixedSpace ρ).subtype
    have hL : L = B.comp (S.comp L) := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (L v).val = P (L v).val
      have hv (i : I) : (ρ i).mulVecLin (L v).val = (L v).val := (L v).property i
      simp only [P,LinearMap.smul_apply,LinearMap.sum_apply,hv,Finset.sum_const,
        Finset.card_univ,← Nat.cast_smul_eq_nsmul K,smul_smul,c]
      rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_smul]
    change LinearMap.trace K _ L = _
    rw [hL]
    trans LinearMap.trace K _ ((S.comp L).comp B)
    · exact LinearMap.trace_comp_comm' _ _
    have eq : (S.comp L).comp B = A.mulVecLin.comp P := rfl
    rw [eq]
    have hsum : A.mulVecLin.comp (∑ i, (ρ i).mulVecLin) = ∑ i, A.mulVecLin.comp (ρ i).mulVecLin := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
    simp only [P,LinearMap.comp_smul,hsum,map_smul,map_sum,ht]
    apply congrArg (fun x : K => c * x)
    apply Finset.sum_congr rfl
    intro i _
    have hm : A.mulVecLin.comp (ρ i).mulVecLin = (A * ρ i).mulVecLin := by
      apply LinearMap.ext
      intro v
      change A *ᵥ ((ρ i) *ᵥ v) = (A * ρ i) *ᵥ v
      rw [mulVec_mulVec]
    rw [hm, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))]
    change (LinearMap.toMatrix' (A * ρ i).mulVecLin).trace = _
    exact congrArg Matrix.trace (LinearMap.toMatrix'.apply_symm_apply (A * ρ i))
  refine ⟨h,formula,ht,?_⟩
  · intro trivial
    have he (i : I) : (F * J i).trace = F.trace := by
      rw [ht,trivial,mul_one]
      simp [A,graded,Matrix.trace]
    have hh := formula
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
      inv_mul_cancel₀ (show (Fintype.card I : K) ≠ 0 by exact_mod_cast Fintype.card_ne_zero),one_mul] at hh
    exact ⟨hh,fun i => (he i).trans hh.symm⟩
