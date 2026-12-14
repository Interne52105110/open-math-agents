import OMAStatements.S_mo_464419
import Mathlib

/-!
The right shift is an isometry. The segment to the shifted vector avoids
zero by induction on coordinates. The segment from there to the first
basis vector avoids zero by its initial coordinate. Normalize both paths.
-/

open OMA.S_mo_464419 in
theorem OMA.solution : type_of% @OMA.S_mo_464419.main := by
  let E := lp (fun _ : ℕ => ℝ) 2
  let S := Metric.sphere (0 : E) 1
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  let T : E → E := fun x => ⟨fun n => Nat.casesOn (motive := fun _ => ℝ) n (0 : ℝ) (fun k => x k), by
    apply memℓp_gen
    apply (summable_nat_add_iff 1).mp
    exact (lp.hasSum_norm hp x).summable⟩
  have hT (x : E) : ‖T x‖ = ‖x‖ := by
    rw [lp.norm_eq_tsum_rpow hp (T x), lp.norm_eq_tsum_rpow hp x,
      ((lp.hasSum_norm hp (T x)).summable).tsum_eq_zero_add]
    have h0 : T x 0 = 0 := rfl
    rw [h0, norm_zero, Real.zero_rpow hp.ne', zero_add]
  have ct : Continuous T := by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro x y
    have H : T x - T y = T (x - y) := by
      apply lp.ext
      funext n
      cases n with
      | zero => exact sub_zero (0 : ℝ)
      | succ k => rfl
    rw [dist_eq_norm, dist_eq_norm, H, hT]
  have ns (x : S) : ‖x.val‖ = 1 := by
    have h := x.property
    change x.val ∈ Metric.sphere (0 : E) 1 at h
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have shift_mem (x : S) : T x.val ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, hT, ns]
  let F : C(S, S) := ⟨fun x => ⟨T x.val, shift_mem x⟩,
    (ct.comp continuous_subtype_val).subtype_mk shift_mem⟩
  let e : E := lp.single (E := fun _ : ℕ => ℝ) 2 0 1
  let a : S := ⟨e, by
    rw [Metric.mem_sphere, dist_zero_right, lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]⟩
  have join (f g : C(S, S))
      (hne : ∀ (t : ℝ) (x : S), (1 - t) • (f x).val + t • (g x).val ≠ (0 : E)) :
      f.Homotopic g := by
    let L : unitInterval × S → E := fun p =>
      (1 - (p.1 : ℝ)) • (f p.2).val + (p.1 : ℝ) • (g p.2).val
    have cl : Continuous L := by unfold L; fun_prop
    have hn (p : unitInterval × S) : ‖L p‖ ≠ 0 := norm_ne_zero_iff.mpr (hne _ _)
    have mem (p : unitInterval × S) : ‖L p‖⁻¹ • L p ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg
        (norm_nonneg _), inv_mul_cancel₀ (hn p)]
    refine ⟨{ toFun := fun p => ⟨‖L p‖⁻¹ • L p, mem p⟩
              continuous_toFun := ((cl.norm.inv₀ hn).smul cl).subtype_mk mem
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      simp [L, ns]
    · intro x
      apply Subtype.ext
      simp [L, ns]
  apply (contractible_iff_id_nullhomotopic S).mpr
  refine ⟨a, (join (ContinuousMap.id S) F ?_).trans (join F (ContinuousMap.const S a) ?_)⟩
  · intro t x h
    change (1 - t) • x.val + t • T x.val = (0 : E) at h
    by_cases ht : t = 1
    · rw [ht, sub_self, zero_smul, zero_add, one_smul] at h
      have hh := hT x.val
      rw [h, norm_zero, ns] at hh
      exact zero_ne_one hh
    have hx : x.val = (0 : E) := by
      apply lp.ext
      funext n
      change x.val n = (0 : ℝ)
      induction n with
      | zero =>
        have H := congrArg (fun y : E => y 0) h
        change (1 - t) * x.val 0 + t * 0 = 0 at H
        rw [mul_zero, add_zero] at H
        exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (Ne.symm ht))
      | succ n ih =>
        have H := congrArg (fun y : E => y (n + 1)) h
        change (1 - t) * x.val (n + 1) + t * x.val n = 0 at H
        rw [ih, mul_zero, add_zero] at H
        exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (Ne.symm ht))
    exact one_ne_zero ((ns x).symm.trans (norm_eq_zero.mpr hx))
  · intro t x h
    change (1 - t) • T x.val + t • e = (0 : E) at h
    have H := congrArg (fun y : E => y 0) h
    change (1 - t) * 0 + t * e 0 = 0 at H
    have he : e 0 = 1 := lp.single_apply_self _ _ _
    rw [he, mul_one, mul_zero, zero_add] at H
    rw [H, sub_zero, one_smul, zero_smul, add_zero] at h
    have hh := hT x.val
    rw [h, norm_zero, ns] at hh
    exact zero_ne_one hh
