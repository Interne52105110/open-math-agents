import OMAStatements.S_mo_359235
import Mathlib

/-!
Use radial coordinates and logarithmic radius modulo the integers.
Translation in logarithmic radius scales the original vector exponentially.
Evaluation at one computes the last dimension.
-/

open OMA.S_mo_359235 in
theorem OMA.solution : type_of% @OMA.S_mo_359235.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p
    by_contra! h
    exact p.property (show p.val = 0 from Prod.ext h.1 h.2)
  · intro p hp
    refine ⟨?_,?_,?_,?_⟩
    · unfold chartX
      fun_prop (disch := assumption)
    · exact Prod.ext rfl (div_mul_cancel₀ _ hp)
    · intro a ha
      refine Prod.ext ?_ rfl
      change (a • p.2)/(a • p.1) = p.2/p.1
      rw [Complex.real_smul,Complex.real_smul]
      exact mul_div_mul_left _ _ (by exact_mod_cast ha)
    · intro h
      constructor
      · exact Prod.ext (inv_div _ _).symm (div_mul_cancel₀ _ hp).symm
      · unfold switchChart
        have hn : (chartX p).1 ≠ 0 := div_ne_zero h hp
        fun_prop (disch := assumption)
  · intro p hp
    constructor
    · unfold undoX
      fun_prop
    · exact Prod.ext (mul_div_cancel_right₀ _ hp) rfl
  · let e : Punctured ≃ₜ Sphere3 × ℝ := (homeomorphUnitSphereProd Plane).trans
      ((Homeomorph.refl Sphere3).prodCongr Real.expOrderIso.toHomeomorph.symm)
    let c : ℝ → AddCircle (1:ℝ) := (↑)
    have hc : IsOpenQuotientMap c := QuotientAddGroup.isOpenQuotientMap_mk
    refine ⟨Prod.map id c ∘ e, (IsOpenQuotientMap.id.prodMap hc).comp e.isOpenQuotientMap, ?_⟩
    have mul (q : Punctured) (a : ℝ) :
        (e.symm ((e q).1,a+(e q).2)).val = Real.exp a • q.val := by
      have g (z : Sphere3 × ℝ) : (e.symm z).val = Real.exp z.2 • z.1.val := rfl
      have h := g (e q)
      rw [e.symm_apply_apply] at h
      rw [g,show Real.exp (a+(e q).2) = _ from Real.exp_add _ _,mul_smul,← h]
    intro p q
    change ((e p).1,c (e p).2) = ((e q).1,c (e q).2) ↔ _
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h,k⟩
      change ((e p).2 : AddCircle (1:ℝ)) = ↑(e q).2 at k
      rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff] at k
      obtain ⟨n,hn⟩ := k
      rw [zsmul_eq_mul,mul_one] at hn
      refine ⟨n,?_⟩
      rw [← mul,hn,sub_add_cancel,← h,Prod.mk.eta,e.symm_apply_apply]
    · rintro ⟨n,hn⟩
      have g : e p = ((e q).1,(n:ℝ)+(e q).2) :=
        e.toEquiv.eq_symm_apply.mp (Subtype.ext (hn.trans (mul q n).symm))
      rw [g]
      refine ⟨rfl,?_⟩
      change (↑((n:ℝ)+(e q).2) : AddCircle (1:ℝ)) = ↑(e q).2
      rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
      exact ⟨n,by simp [zsmul_eq_mul]⟩
  · let f : (ℤ →+ ℚ) →ₗ[ℚ] ℚ := {
      toFun := fun g => g 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    have bij : Function.Bijective f := by
      constructor
      · intro g h e
        change g 1 = h 1 at e
        apply AddMonoidHom.ext
        intro n
        simpa using (show g (n • (1:ℤ)) = h (n • (1:ℤ)) by rw [map_zsmul,map_zsmul,e])
      · intro a
        exact ⟨⟨⟨fun n : ℤ => (n:ℚ)*a, by simp⟩,by intros; simp [add_mul]⟩,
          show ((1:ℤ):ℚ)*a = a by simp⟩
    rintro ⟨k,h⟩
    rw [(LinearEquiv.ofBijective f bij).finrank_eq,Module.finrank_self] at h
    omega
