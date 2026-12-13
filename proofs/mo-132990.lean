import OMAStatements.S_mo_132990
import Mathlib

/-!
Work locally on each side of zero and take the two one-sided limits.
Each application of the chain rule supplies one square-root factor.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_132990.main := by
  constructor
  · intro l hl
    let a := Real.sqrt l
    have ha : a ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
    have hsq : a ^ 2 = l := Real.sq_sqrt hl.le
    intro G G'
    refine ⟨by simp [G], ?_, ?_, ?_, ?_⟩
    · intro t ht
      have h : HasDerivAt (fun s => a * s) a t := by
        simpa using (hasDerivAt_id' t).const_mul a
      have e : G =ᶠ[𝓝 t] fun s => Real.sin (a * s) / a := by
        filter_upwards [Ioi_mem_nhds ht] with s hs using if_pos (le_of_lt hs)
      have f : G' =ᶠ[𝓝 t] fun s => Real.cos (a * s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs using if_pos (le_of_lt hs)
      rw [e.eq_of_nhds, f.eq_of_nhds]
      constructor
      · apply HasDerivAt.congr_of_eventuallyEq _ e
        simpa only [mul_div_cancel_right₀ _ ha] using h.sin.div_const a
      · apply HasDerivAt.congr_of_eventuallyEq _ f
        convert! h.cos using 1
        rw [← hsq]
        field_simp
    · intro t ht
      have e : G =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs using if_neg (not_le.mpr hs)
      have f : G' =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs using if_neg (not_le.mpr hs)
      rw [e.eq_of_nhds, f.eq_of_nhds, mul_zero]
      exact ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e,
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq f⟩
    · have h : Tendsto (fun s => Real.cos (a * s)) (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
        have hc : Continuous (fun s : ℝ => Real.cos (a * s)) := by fun_prop
        simpa using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs using (if_pos (le_of_lt hs)).symm
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs using (if_neg (not_le.mpr hs)).symm
  · intro l t ψ ψ' ψ'' hl h k
    have d : HasDerivAt (fun s => Real.sqrt l * s) (Real.sqrt l) t := by
      simpa using (hasDerivAt_id' t).const_mul (Real.sqrt l)
    refine ⟨?_, ?_, (mul_add _ _ _).symm⟩
    · rw [mul_comm (Real.sqrt l) (ψ' _)]
      exact h.comp t d
    · convert! (k.comp t d).const_mul (Real.sqrt l) using 1
      linear_combination -ψ'' (Real.sqrt l * t) * (Real.sq_sqrt hl.le)
