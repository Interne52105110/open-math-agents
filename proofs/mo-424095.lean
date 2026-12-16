import OMAStatements.S_mo_424095
import Mathlib

/-!
Rotate each disk by the conjugate of its circle coordinate.
The two faces cover the sphere, and compactness gives the quotient map.
-/

open scoped ComplexConjugate in
open OMA.S_mo_424095 in
theorem OMA.solution : type_of% @OMA.S_mo_424095.main := by
  have hu (z : U) : ‖z.val‖ = 1 := by simp
  have hd (z : D) : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  have hc (z : U) : z.val * conj z.val = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  have cancel (x : ℂ) (z : U) : x * conj z.val * z.val = x := by
    rw [mul_assoc, mul_comm (conj _), hc, mul_one]
  let L : D × U → S3 := fun x => ⟨(x.1.val * conj x.2.val, x.2.val), by
    simp [Prod.norm_def, hu, max_eq_right (hd x.1)]⟩
  let R : U × D → S3 := fun y => ⟨(y.1.val, y.2.val * conj y.1.val), by
    simp [Prod.norm_def, hu, max_eq_left (hd y.2)]⟩
  refine ⟨Sum.elim L R, ?_, ?_, ?_, ?_⟩
  · let _ : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let _ : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    apply Topology.IsQuotientMap.of_surjective_continuous
    · rintro ⟨⟨a,b⟩,h⟩
      simp only [Metric.mem_sphere, dist_zero_right, Prod.norm_def] at h
      rcases le_total ‖a‖ ‖b‖ with hab | hab
      · rw [max_eq_right hab] at h
        let z : U := ⟨b, by simpa [Metric.mem_sphere] using h⟩
        refine ⟨.inl (⟨a*b, by simp [Metric.mem_closedBall, h, hab.trans_eq h]⟩, z), ?_⟩
        apply Subtype.ext
        change (a*b*conj b,b) = (a,b)
        rw [mul_assoc, show b * conj b = 1 from hc z, mul_one]
      · rw [max_eq_left hab] at h
        let z : U := ⟨a, by simpa [Metric.mem_sphere] using h⟩
        refine ⟨.inr (z, ⟨b*a, by simp [Metric.mem_closedBall, h, hab.trans_eq h]⟩), ?_⟩
        apply Subtype.ext
        change (a,b*a*conj a) = (a,b)
        rw [mul_assoc, show a * conj a = 1 from hc z, mul_one]
    · apply Continuous.sumElim
      · unfold L
        fun_prop
      · unfold R
        fun_prop
  · intro x y h
    change L x = L y at h
    have e := congrArg (fun z : S3 => z.val.1 * z.val.2) h
    exact Prod.ext (Subtype.ext (by simpa [L, cancel] using e))
      (Subtype.ext (congrArg (fun z : S3 => z.val.2) h))
  · intro x y h
    change R x = R y at h
    have e := congrArg (fun z : S3 => z.val.2 * z.val.1) h
    exact Prod.ext (Subtype.ext (congrArg (fun z : S3 => z.val.1) h))
      (Subtype.ext (by simpa [R, cancel] using e))
  · intro x y
    change L x = R y ↔ _
    constructor
    · intro h
      have e : y.1.val = x.1.val * conj x.2.val := congrArg (fun z : S3 => z.val.1) h.symm
      have d := congrArg (fun z : S3 => z.val.1 * z.val.2) h
      refine ⟨by have hy := hu y.1; rw [e, norm_mul, Complex.norm_conj, hu, mul_one] at hy; exact hy, e, ?_⟩
      change x.1.val * conj x.2.val * x.2.val = y.1.val * (y.2.val * conj y.1.val) at d
      rw [cancel, mul_comm y.1.val, cancel] at d
      exact d.symm
    · rintro ⟨_,e,d⟩
      apply Subtype.ext
      refine Prod.ext e.symm ?_
      change x.2.val = y.2.val * conj y.1.val
      apply mul_right_cancel₀ (show y.1.val ≠ 0 by intro h; have := hu y.1; simp [h] at this)
      rw [cancel, d, e, mul_comm, cancel]
