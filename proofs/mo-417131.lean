import OMAStatements.S_mo_417131
import Mathlib

/-! The second component of such a field would be a continuous function on the plane taking opposite
values at a point and at its image under the deck map, so it would vanish somewhere, against the
unit length condition (the first component is zero). -/

theorem OMA.solution : type_of% @OMA.S_mo_417131.main := by
  rintro ⟨V, hc, hd, h1, h2⟩
  have hv : Continuous fun p : OMA.S_mo_417131.Plane => (V p).2 := continuous_snd.comp hc
  have hneg : (V (OMA.S_mo_417131.deck (0, 0))).2 = -(V (0, 0)).2 := by
    rw [hd]
    rfl
  have h0 : (0 : ℝ) ∈ Set.range fun p : OMA.S_mo_417131.Plane => (V p).2 := by
    rcases le_total (V (0, 0)).2 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hv ⟨(0, 0), h⟩
        ⟨OMA.S_mo_417131.deck (0, 0),
          (by linarith [hneg] : (0 : ℝ) ≤ (V (OMA.S_mo_417131.deck (0, 0))).2)⟩
    · exact mem_range_of_exists_le_of_exists_ge hv
        ⟨OMA.S_mo_417131.deck (0, 0),
          (by linarith [hneg] : (V (OMA.S_mo_417131.deck (0, 0))).2 ≤ 0)⟩ ⟨(0, 0), h⟩
  obtain ⟨p, hp⟩ := h0
  have hp' : (V p).2 = 0 := hp
  have h3 := h2 p
  rw [h1 p, hp'] at h3
  norm_num at h3
