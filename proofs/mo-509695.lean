import OMAStatements.S_mo_509695
import Mathlib

/-!
Multiplying a proposed extension by the coordinate gives limit zero,
although the product is one away from the origin.
-/

open OMA.S_mo_509695 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_509695.main := by
  refine ⟨⟨id, differentiable_id⟩, ⟨fun _ => 0, differentiable_const _⟩,
    fun _ => ⟨rfl, rfl⟩, ?_, ⟨fun _ => 0, analyticAt_const, Filter.EventuallyEq.rfl⟩⟩
  rintro ⟨g, hg, he⟩
  have ht := (continuousAt_id.mul hg.continuousAt).continuousWithinAt
    (s := {0}ᶜ)
  have ho : Filter.Tendsto (fun z : ℂ => z * g z) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [he, self_mem_nhdsWithin] with z hz hn
    change z⁻¹ = g z at hz
    rw [← hz, mul_inv_cancel₀ hn]
  have h := tendsto_nhds_unique ht ho
  simp at h