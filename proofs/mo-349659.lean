import OMAStatements.S_mo_349659
import Mathlib

/-!
The trivial subgroup belongs to every family by downward closure.
Finiteness passes to subgroups and images, and all conditions pass to intersections.
-/

open OMA.S_mo_349659 in
theorem OMA.solution : type_of% @OMA.S_mo_349659.main := by
  intro G _
  refine ⟨⟨⟨⊥, rfl⟩, ?_, ?_⟩, ⟨⟨⊥, inferInstanceAs (Finite (⊥ : Subgroup G))⟩, ?_, ?_⟩, ?_⟩
  · intro H K hk h
    change H = ⊥ at h
    exact eq_bot_iff.mpr (h ▸ hk : K ≤ ⊥)
  · intro g H h
    change H = ⊥ at h
    simp [h]
  · intro H K hk h
    change Finite H at h
    exact Finite.of_injective (Subgroup.inclusion hk) (Subgroup.inclusion_injective hk)
  · intro g H h
    change Finite H at h
    exact Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp h).image (conjHom g))
  · intro C hc
    refine ⟨⟨⊥, Set.mem_sInter.mpr ?_⟩, ?_, ?_⟩
    · intro F hF
      obtain ⟨H, hH⟩ := (hc F hF).1
      exact (hc F hF).2.1 H ⊥ bot_le hH
    · intro H K hk h
      exact Set.mem_sInter.mpr fun F hf => (hc F hf).2.1 H K hk (Set.mem_sInter.mp h F hf)
    · intro g H h
      exact Set.mem_sInter.mpr fun F hf => (hc F hf).2.2 g H (Set.mem_sInter.mp h F hf)
