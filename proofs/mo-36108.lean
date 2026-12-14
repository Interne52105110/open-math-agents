import OMAStatements.S_mo_36108
import Mathlib

/-!
Use the first power of a nonconstant circle-valued map on the two-sphere.
Its ambient extension contracts it to a constant, so its class stretch is at
most zero. A zero derivative on the convex disk would force constant values.
-/

open OMA.S_mo_36108 in
theorem OMA.solution : type_of% @OMA.S_mo_36108.main := by
  let H : Euc 2 → Euc 1 := fun x =>
    !₂[Real.sin (Real.pi * x 0), Real.cos (Real.pi * x 0)]
  have hd : ContDiff ℝ 1 H := by
    have hp : ContDiff ℝ 1 (fun x : Euc 2 => x 0) := contDiff_piLp_apply 2
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (contDiff_const.mul hp).sin
    · exact (contDiff_const.mul hp).cos
  have hm (x : Euc 2) : H x ∈ Metric.sphere (0 : Euc 1) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow]
    exact Real.sin_sq_add_cos_sq _
  let F : C(Euc 2, Sphere 1) :=
    ⟨fun x => ⟨H x, hm x⟩, hd.continuous.subtype_mk _⟩
  let f : SphereMap 2 1 := ⟨fun x => F x, F.continuous.comp continuous_subtype_val⟩
  let p : Sphere 2 := ⟨PiLp.single 2 (0 : Fin 3) (1 : ℝ), by
    simp⟩
  let q : Sphere 2 := ⟨PiLp.single 2 (1 : Fin 3) (1 : ℝ), by
    simp⟩
  refine ⟨2, 1, 1, by decide, by decide, f, f, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_bound_of_continuousOn
      (hd.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨max C 0, le_max_right _ _, H, fun _ => rfl, hd.contDiffOn, ?_⟩
    intro x
    refine ⟨fderiv ℝ H x, ((hd.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt, ?_⟩
    intro v _
    exact ((fderiv ℝ H x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hC x x.property).trans (le_max_left _ _)) (norm_nonneg _))
  · refine ⟨p, rfl, ?_⟩
    intro q' _ _ hq
    have hp (x : HomotopyGroup.Pi 2 (Sphere 1) (f p)) : x = x ^ (1 : ℕ) :=
      (pow_one x).symm
    exact hp ⟦loopOf f q' p hq⟧
  · exact ⟨H, hd.contDiffOn, fun x _ => hm x, fun _ => rfl⟩
  · intro G hG hbound
    let c : SphereMap 2 1 := ContinuousMap.const _ (F 0)
    have hh : f.Homotopic c := by
      refine ⟨{ toFun := fun z => F ((1 - (z.1 : ℝ)) • (z.2 : Euc 2))
                continuous_toFun := F.continuous.comp (by fun_prop)
                map_zero_left := ?_
                map_one_left := ?_ }⟩
      · intro x
        simp [f]
      · intro x
        simp [c]
    have hc : SphereBound c 0 := by
      refine ⟨le_rfl, fun _ => H 0, fun _ => rfl, contDiffOn_const, ?_⟩
      intro x
      exact ⟨0, (hasFDerivAt_const _ _).hasFDerivWithinAt, by simp⟩
    have hs : classStretch f ≤ 0 := by
      unfold classStretch
      refine csInf_le ?_ ⟨c, hh, hc⟩
      exact ⟨0, fun _ ⟨_, _, h⟩ => h.1⟩
    have hz (x) (hx : x ∈ disk 2) : fderivWithin ℝ G (disk 2) x = 0 := by
      apply norm_le_zero_iff.mp
      exact (hbound x hx).trans (by simpa using hs)
    have he := (convex_closedBall (0 : Euc 2) 1).is_const_of_fderivWithin_eq_zero
      (hG.1.differentiableOn one_ne_zero) hz
      (Metric.sphere_subset_closedBall p.property) (Metric.sphere_subset_closedBall q.property)
    rw [hG.2.2 p, hG.2.2 q] at he
    change H p = H q at he
    have he' := congrArg (fun x : Euc 1 => x 1) he
    change Real.cos (Real.pi * p.val 0) = Real.cos (Real.pi * q.val 0) at he'
    norm_num [p, q, PiLp.single_apply, Real.cos_pi] at he'
