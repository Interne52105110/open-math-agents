import OMAStatements.S_mo_264486
import Mathlib

/-!
Compact support gives eventual equality to zero.
Use the bounded continuous realization of maps vanishing at infinity and its closed range.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_264486.main := by
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro f _ hf
    exact tendsto_const_nhds.congr'
      ((hasCompactSupport_iff_eventuallyEq.mp hf).symm.filter_mono cocompact_le_coclosedCompact)
  · intro f hc ht
    let g : ZeroAtInftyContinuousMap X ℝ := ⟨⟨f, hc⟩, ht⟩
    exact ⟨‖g.toBCF‖, fun x => g.toBCF.norm_coe_le_norm x⟩
  · let S : Set (BoundedContinuousFunction X ℝ) :=
      {f | Tendsto f (cocompact X) (nhds 0)}
    have mem (f : BoundedContinuousFunction X ℝ) (hf : f ∈ S) :
        Tendsto f (cocompact X) (nhds 0) := hf
    refine ⟨tendsto_const_nhds, ?_, ?_, ?_, ?_⟩
    · intro f hf g hg
      have h := (mem f hf).add (mem g hg)
      rw [add_zero] at h
      exact h
    · intro f hf g hg
      have h := (mem f hf).mul (mem g hg)
      rw [mul_zero] at h
      exact h
    · intro c f hf
      have h := (mem f hf).const_smul c
      rw [smul_zero] at h
      exact h
    · have he : S = Set.range (ZeroAtInftyContinuousMap.toBCF :
          ZeroAtInftyContinuousMap X ℝ → BoundedContinuousFunction X ℝ) := by
        ext f
        constructor
        · intro hf
          exact ⟨⟨⟨f, f.continuous⟩, hf⟩, rfl⟩
        · rintro ⟨g, rfl⟩
          exact g.zero_at_infty'
      change IsClosed S
      rw [he]
      exact ZeroAtInftyContinuousMap.isClosed_range_toBCF
