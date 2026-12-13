import OMAStatements.S_mo_272931
import Mathlib

/-!
Extend the given basis by one vector. Contraction vanishes on the original
basis, hence descends to the quotient. The inverse scales the determinant
of the extended basis by the functional evaluated on the extra vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_272931.main := by
  intro K H _ _ _ _ h hd Γ b
  let v : Fin h → H := fun i => b i
  have hv : LinearIndependent K v :=
    b.linearIndependent.map' Γ.subtype (LinearMap.ker_eq_bot.mpr Γ.subtype_injective)
  obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv (by omega)
  have hc : Fintype.card (Fin (h + 1)) = Module.finrank K H := by simp [hd]
  let B := basisOfLinearIndependentOfCardEqFinrank hx hc
  have hB : ⇑B = Fin.snoc v x := coe_basisOfLinearIndependentOfCardEqFinrank hx hc
  let C (ω : AlternatingMap K H K (Fin (h + 1))) : H →ₗ[K] K :=
    { toFun := fun w => ω (Fin.snoc v w)
      map_add' := fun a d => ω.toMultilinearMap.snoc_add v a d
      map_smul' := fun c a => ω.toMultilinearMap.snoc_smul v c a }
  have hz (ω : AlternatingMap K H K (Fin (h + 1))) : Γ ≤ LinearMap.ker (C ω) := by
    have he : (C ω).comp Γ.subtype = 0 := by
      apply b.ext
      intro i
      change ω (Fin.snoc v (v i)) = 0
      apply ω.map_eq_zero_of_eq _ (i := i.castSucc) (j := Fin.last h)
      · simp
      · exact Fin.castSucc_ne_last i
    intro w hw
    exact DFunLike.congr_fun he (⟨w, hw⟩ : Γ)
  let F : AlternatingMap K H K (Fin (h + 1)) →ₗ[K] ((H ⧸ Γ) →ₗ[K] K) :=
    { toFun := fun ω => Γ.liftQ (C ω) (hz ω)
      map_add' := by
        intro a d
        apply LinearMap.ext
        intro y
        obtain ⟨w, rfl⟩ := Γ.mkQ_surjective y
        rfl
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro y
        obtain ⟨w, rfl⟩ := Γ.mkQ_surjective y
        rfl }
  refine ⟨{ F with
    invFun := fun f => f (Γ.mkQ x) • B.det
    left_inv := ?_
    right_inv := ?_ }, fun _ _ => rfl⟩
  · intro ω
    change ω (Fin.snoc v x) • B.det = ω
    rw [← hB]
    exact (ω.eq_smul_basis_det B).symm
  · intro f
    let ω := f (Γ.mkQ x) • B.det
    have he : (F ω).comp Γ.mkQ = f.comp Γ.mkQ := by
      apply B.ext
      intro i
      rw [hB]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        change f (Γ.mkQ x) * B.det (Fin.snoc v x) = f (Γ.mkQ x)
        rw [← hB, B.det_self, mul_one]
      · rw [Fin.snoc_castSucc]
        have hj : Γ.mkQ (v j) = 0 := Submodule.Quotient.mk_eq_zero Γ |>.mpr (b j).property
        simp [hj]
    apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := Γ.mkQ_surjective y
    exact DFunLike.congr_fun he w
