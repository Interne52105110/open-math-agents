import OMAStatements.S_mo_365457
import Mathlib

/-!
At a putative crossing point use both copies of the initial endpoint and one
copy of the final endpoint. Two comparison angles are straight, while the
remaining angle is positive because the two initial points are separated.
-/

open OMA.S_mo_365457 in
theorem OMA.solution : type_of% @OMA.S_mo_365457.main := by
  rintro X _ B _ closed ⟨k,hk,h⟩ γ seg h0 h1 t ht hit
  have iso : Isometry (Subtype.val : B → X) := Isometry.of_dist_eq fun _ _ => rfl
  let L := Metric.toGlueL iso iso
  let R := Metric.toGlueR iso iso
  have l (x y : X) : dist (L x) (L y) = dist x y :=
    (Metric.toGlueL_isometry iso iso).dist_eq x y
  have r (x y : X) : dist (R x) (R y) = dist x y :=
    (Metric.toGlueR_isometry iso iso).dist_eq x y
  have cr : L (γ t) = R (γ t) := congrFun (Metric.toGlue_commute iso iso) ⟨γ t,hit⟩
  have cross (x y : X) : dist (L x) (R y) = ⨅ p : B, dist x p.val + dist y p.val :=
    add_zero _
  have a : 0 < dist (γ t) (γ 0) := dist_pos.mpr fun e => h0 (e ▸ hit)
  have b : 0 < dist (γ t) (γ 1) := dist_pos.mpr fun e => h1 (e ▸ hit)
  have path : dist (γ 0) (γ 1) = dist (γ t) (γ 0) + dist (γ t) (γ 1) := by
    rw [seg t ht 0 (Set.left_mem_Icc.mpr zero_le_one),
      seg t ht 1 (Set.right_mem_Icc.mpr zero_le_one),sub_zero,abs_of_nonneg ht.1,
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring
  have c : dist (L (γ t)) (R (γ 0)) = dist (γ t) (γ 0) := by rw [cr,r]
  have d : dist (L (γ 1)) (R (γ 0)) = dist (γ t) (γ 1) + dist (γ t) (γ 0) := by
    apply le_antisymm
    · exact (dist_triangle _ (L (γ t)) _).trans (by rw [c,l,dist_comm (γ 1)])
    rw [cross,add_comm,← path]
    apply le_ciInf
    intro p
    rw [add_comm,dist_comm (γ 1)]
    exact dist_triangle _ _ _
  have sep : 0 < dist (R (γ 0)) (L (γ 0)) := by
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl (γ 0) h0
    rw [dist_comm,cross]
    refine lt_of_lt_of_le hε (le_ciInf fun p => ?_)
    have bound : ε ≤ dist (γ 0) p.val := by
      by_contra! hlt
      exact hball (Metric.mem_ball.mpr (by rwa [dist_comm])) p.property
    linarith
  have straight (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      comparisonAngle k u v (u+v) = Real.pi := by
    have H := mul_pos (Real.sinh_pos_iff.mpr (mul_pos hk hu))
      (Real.sinh_pos_iff.mpr (mul_pos hk hv))
    unfold comparisonAngle
    rw [mul_add, Real.cosh_add, ← Real.arccos_neg_one]
    congr 1
    rw [div_eq_iff H.ne']
    ring
  have angle (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      0 < comparisonAngle k u u v := by
    have H := Real.sinh_pos_iff.mpr (mul_pos hk hu)
    rw [comparisonAngle,Real.arccos_pos,div_lt_iff₀ (mul_pos H H)]
    nlinarith [Real.cosh_sq_sub_sinh_sq (k*u), Real.one_lt_cosh.mpr (mul_pos hk hv).ne']
  have bad := h (L (γ t)) (L (γ 0)) (L (γ 1)) (R (γ 0))
    (by rw [l]; exact a) (by rw [l]; exact b) (by rw [c]; exact a)
  rw [l,l,l,c,path,d,straight _ _ a b,straight _ _ b a] at bad
  linarith [angle _ _ a sep]
