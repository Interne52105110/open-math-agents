import OMAStatements.S_mo_353043
import Mathlib

/-!
Test openness and closedness on each summand of the quotient map.
In the closed case the union of pieces missing the point pulls back to
a finite union of closed overlaps on every summand. Its complement gives
the required neighborhood.
-/

open Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_353043.main := by
  intro ι X Y _ _ q hq A overlap
  have cover (y : Y) : ∃ i, y ∈ A i := by
    obtain ⟨⟨i, z⟩, hz⟩ := hq.surjective y
    exact ⟨i, z, hz⟩
  constructor
  · intro j
    exact hq.1.isClosed_preimage.symm.trans isClosed_sigma_iff
  intro h x
  obtain ⟨i, z, hz⟩ := cover x
  rcases h with ho | ⟨hc, hf⟩
  · have hi : IsOpen (A i) :=
      hq.1.isOpen_preimage.mp (isOpen_sigma_iff.mpr fun k => ho k i)
    refine ⟨{i}, finite_singleton i, ?_, ?_⟩
    · rintro j (rfl : j = i)
      exact ⟨z, hz⟩
    · simpa using hi.mem_nhds (show x ∈ A i from ⟨z, hz⟩)
  · let J := {j | x ∈ A j}
    have hJ : J.Finite := (hf i).subset fun j hj => ⟨z, show (q ∘ Sigma.mk i) z ∈ A j from
      hz.symm ▸ (show x ∈ A j from hj)⟩
    let B := ⋃ j ∈ Jᶜ, A j
    have hB : IsClosed B := by
      apply hq.1.isClosed_preimage.mp
      apply isClosed_sigma_iff.mpr
      intro k
      let S := {j | (overlap k j).Nonempty} ∩ Jᶜ
      have hS : S.Finite := (hf k).subset inter_subset_left
      have he : Sigma.mk k ⁻¹' (q ⁻¹' B) = ⋃ j ∈ S, overlap k j := by
        ext w
        change (q ∘ Sigma.mk k) w ∈ B ↔ _
        constructor
        · intro hw
          obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.mp hw
          exact mem_iUnion₂.mpr ⟨j, ⟨⟨w, hwj⟩, hj⟩, hwj⟩
        · intro hw
          obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.mp hw
          exact mem_iUnion₂.mpr ⟨j, hj.2, hwj⟩
      rw [he]
      exact hS.isClosed_biUnion fun j _ => hc k j
    have hx : x ∈ Bᶜ := by
      intro hxB
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxB
      exact hj hxj
    refine ⟨J, hJ, fun _ hj => hj, Filter.mem_of_superset (hB.isOpen_compl.mem_nhds hx) ?_⟩
    intro y hy
    obtain ⟨j, hj⟩ := cover y
    have hjJ : j ∈ J := by
      by_contra hn
      exact hy (mem_iUnion₂.mpr ⟨j, hn, hj⟩)
    exact mem_iUnion₂.mpr ⟨j, hjJ, hj⟩
