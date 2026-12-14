import OMAStatements.S_mo_299328
import Mathlib

/-!
A horizontal lift is isometric, so its variation equals that of the identity.
For the lower bound apply the triangle inequality and bound endpoint distance by variation.
-/

open Set OMA.S_mo_299328 in
theorem OMA.solution : type_of% @OMA.S_mo_299328.main := by
  have hs : ‖horizontalStep‖ = 1 := by
    rw [horizontalStep, WithLp.norm_toLp_fst, norm_one]
  refine ⟨?_,?_,?_⟩
  · intro c
    obtain ⟨y,_,rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) c
    let f : ℝ → Plane := fun x => WithLp.toLp 2 (x,y)
    have sub (a b : ℝ) : f a - f b = WithLp.toLp 2 (a-b,(0 : ℝ)) := by
      change WithLp.toLp 2 (a-b,y-y) = _
      rw [sub_self]
    have iso : Isometry f := Isometry.of_dist_eq fun a b => by
      rw [dist_eq_norm, sub, WithLp.norm_toLp_fst, dist_eq_norm]
    refine ⟨f,⟨iso.continuous.continuousOn,?_⟩,?_,?_,?_⟩
    · change ((↑(1 : ℝ) : UnitCircle), (↑y : UnitCircle)) = (↑(0 : ℝ),↑y)
      rw [AddCircle.coe_period, AddCircle.coe_zero]
    · rw [winding,sub,sub_zero]
      rfl
    · have eq : curveLength f = eVariationOn (id : ℝ → ℝ) (Icc 0 1) := by
        simp only [curveLength,eVariationOn,iso.edist_eq,id_eq]
      rw [eq,eVariationOn_id_Icc,sub_zero,ENNReal.ofReal_one]
    · ext p
      constructor
      · rintro ⟨x,_,rfl⟩
        rfl
      · intro hp
        obtain ⟨x,hx,h⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) p.1
        exact ⟨x,Ico_subset_Icc_self hx,Prod.ext h (Eq.symm hp)⟩
  · intro n γ w _ h
    calc
      1 = ENNReal.ofReal ‖∑ i, (w i : ℝ) • winding (γ i)‖ := by rw [h,hs,ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (∑ i, ‖(w i : ℝ) • winding (γ i)‖) :=
        ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ ≤ _ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [winding, ← dist_eq_norm, ← edist_dist]
        exact eVariationOn.edist_le _ (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  · intro e
    have h : ((0,0) : FlatTorus) ∈ horizontalSlice ((1 / 2 : ℝ) : UnitCircle) :=
      e ▸ (show ((0,0) : FlatTorus) ∈ horizontalSlice 0 from rfl)
    have bad : ((1 / 2 : ℝ) : UnitCircle) = 0 := Eq.symm h
    exact (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp bad)
