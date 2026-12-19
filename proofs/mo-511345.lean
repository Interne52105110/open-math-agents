import OMAStatements.S_mo_511345
import Mathlib

/-!
Rescaling by k gives a smooth kth root vanishing at zero.
Right slopes are nonpositive and lines realize all allowed speeds.
-/

open OMA.S_mo_511345 Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_mo_511345.main := by
  have line (v : ℝ) : HasDerivAt (fun t : ℝ => v * t) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul v
  have hv : velocities u.val = Iic 0 := by
    ext v
    constructor
    · rintro ⟨γ, _, hz, hd, he⟩
      change v ≤ 0
      apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
      filter_upwards [he, self_mem_nhdsWithin] with t ht ht'
      rw [slope_def_field, hz, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (expNegInvGlue.zero_iff_nonpos.mp ht)
        (le_of_lt (show 0 < t from ht'))
    · intro h
      refine ⟨fun t => v * t, by fun_prop, mul_zero _, line v, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact expNegInvGlue.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg h (le_of_lt (show 0 < t from ht)))
  have ha : velocities (fun _ => 0) = univ := by
    exact eq_univ_of_forall fun v =>
      ⟨fun t => v * t, by fun_prop, mul_zero _, line v, Eventually.of_forall fun _ => rfl⟩
  refine ⟨?_, expNegInvGlue.zero, ?_, hv, ha, ?_⟩
  · intro h
    change ∀ᶠ x in 𝓝 (0 : ℝ), expNegInvGlue x = 0 at h
    have hh : ∀ᶠ x in 𝓝[>] (0 : ℝ), expNegInvGlue x = 0 := h.filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx, hp⟩ := (hh.and self_mem_nhdsWithin).exists
    exact (expNegInvGlue.pos_of_pos hp).ne' hx
  · intro k
    have hu : u ∈ m ^ k := by
      by_cases hk : k = 0
      · simp [hk]
      have hp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      let f : A := ⟨fun x => expNegInvGlue (k * x),
        expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id)⟩
      have hf : f ∈ m := by
        change expNegInvGlue ((k : ℝ) * 0) = 0
        rw [mul_zero, expNegInvGlue.zero]
      have he : f ^ k = u := by
        apply Subtype.ext
        funext x
        rw [Subring.coe_pow, Pi.pow_apply]
        change expNegInvGlue (k * x) ^ k = expNegInvGlue x
        by_cases hx : x ≤ 0
        · rw [expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hx),
            expNegInvGlue.zero_of_nonpos hx, zero_pow hk]
        have hx' := lt_of_not_ge hx
        rw [expNegInvGlue, if_neg (mul_pos hp hx').not_ge, expNegInvGlue, if_neg hx,
          ← Real.exp_nat_mul]
        congr 1
        field_simp
      rw [← he]
      exact Ideal.pow_mem_pow hf k
    have hs : Ideal.span ({u} : Set A) ≤ m ^ k := Ideal.span_le.mpr (singleton_subset_iff.mpr hu)
    rw [sup_assoc, sup_eq_right.mpr hs]
  · rw [hv, ha]
    intro h
    have h1 : (1 : ℝ) ∈ Iic 0 := by rw [h]; exact mem_univ _
    norm_num at h1
