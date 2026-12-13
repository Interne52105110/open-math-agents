import OMAStatements.S_mo_368381
import Mathlib

/-!
Embed by constant germs. The sequence of natural numbers exceeds every
constant eventually, while its reciprocal tends to zero from above.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_368381.main := by
  intro U hU
  rw [Nat.cofinite_eq_atTop] at hU
  let e : ℝ →+* Germ (U : Filter ℕ) ℝ := {
    toFun := Germ.const
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  let w : Germ (U : Filter ℕ) ℝ := (fun n : ℕ => (n : ℝ))
  have hw (r : ℝ) : e r < w := by
    exact Germ.coe_lt.mpr ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop r) |>.filter_mono hU)
  refine ⟨e, fun _ _ h => Germ.const_lt h, ?_, ?_, w, hw⟩
  · intro hs
    obtain ⟨r, hr⟩ := hs w
    exact (hw r).ne hr
  · refine ⟨((fun n : ℕ => (n : ℝ)⁻¹) : Germ (U : Filter ℕ) ℝ), ?_, ?_⟩
    · apply Germ.coe_lt.mpr
      apply Eventually.filter_mono hU
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change 0 < (n : ℝ)⁻¹
      positivity
    · intro r hr
      exact Germ.coe_lt.mpr ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.eventually
        (gt_mem_nhds hr) |>.filter_mono hU)
