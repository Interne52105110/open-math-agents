import OMAStatements.S_mo_215054
import Mathlib

/-!
Use the Euclidean universal cover of the circle. Opposite inward normals
cannot be joined without the vertical coordinate vanishing.
-/

open OMA.S_mo_215054 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215054.main) := by
  intro h
  have hd (x v t : ℝ) : deriv (fun s : ℝ => x + s • v) t = v := by
    simp
  let g : Geometry ℝ :=
    { metric := fun _ => ContinuousLinearMap.mul ℝ ℝ
      metric_smooth := contDiff_const
      metric_symm := fun _ u v => mul_comm u v
      metric_pos := fun _ _ hu => mul_self_pos.mpr hu
      connection := fun _ => 0
      connection_smooth := contDiff_const
      torsion_free := by simp
      compatible := by simp
      exponential := Equiv.addLeft
      exponential_smooth := fun x => contDiff_const.add contDiff_id
      inverse_smooth := by
        intro x
        change ContDiff ℝ _ (fun y : ℝ => -x + y)
        exact contDiff_const.add contDiff_id
      exponential_zero := fun x => add_zero x
      initial_velocity := fun x v => hd x v 0
      geodesic_equation := by
        intro x v t
        change deriv (deriv (fun s : ℝ => x + s • v)) t + 0 = 0
        rw [show deriv (fun s : ℝ => x + s • v) = fun _ => v from funext (hd x v)]
        simp }
  have hl : IsLiftedMetric g ((↑) : ℝ → AddCircle (1 : ℝ)) := by
    refine ⟨QuotientAddGroup.mk_surjective, AddCircle.isCoveringMap_coe _, ?_⟩
    intro x y he
    refine ⟨Equiv.addLeft (y - x), sub_add_cancel _ _, contDiff_const.add contDiff_id,
      contDiff_const.add contDiff_id, ?_, ?_⟩
    · intro z
      change ((↑(y - x + z) : AddCircle (1 : ℝ))) = _
      simp [he]
    · intro z u v
      change g.metric _ (fderiv ℝ (fun a : ℝ => y - x + a) z u)
        (fderiv ℝ (fun a : ℝ => y - x + a) z v) = _
      simp [g]
  obtain ⟨k, hk⟩ := h ℝ (AddCircle (1 : ℝ)) g _ hl 0
  have hb (x : ℝ) : g.baseDist 0 x = |x| := by
    change Real.sqrt ((-0 + x) * (-0 + x)) = |x|
    simp [Real.sqrt_mul_self_eq_abs]
  have hn (x : ℝ) : (g.inwardNormal 0 x).2 = - |x|⁻¹ * x := by
    unfold Geometry.inwardNormal
    rw [hb]
    change - |x|⁻¹ • deriv (fun s : ℝ => (0 : ℝ) + s • (-0 + x)) 1 = _
    rw [hd, neg_zero, zero_add, smul_eq_mul]
  have hh := hk 2 (-2) (by rw [hb]; norm_num) (by rw [hb]; norm_num)
  apply (ne_of_lt (lt_of_le_of_lt hh (ENNReal.mul_lt_top ENNReal.coe_lt_top
    ENNReal.ofReal_lt_top)))
  unfold Geometry.sasakiDist
  apply top_unique
  refine le_iInf fun γ => ?_
  obtain ⟨f, h0, h1, hc, hz⟩ := γ
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn.snd (show (0 : ℝ) ∈ Icc (f 0).2 (f 1).2 by
      rw [h0, h1, hn, hn]; norm_num)
  exact (hz t ht he).elim
