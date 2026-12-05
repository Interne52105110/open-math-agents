import OMAStatements.S_mo_357764
import Mathlib

/-!
Pure unfolding. If r is below the supremum, some certified exponent α exceeds r, and its
certifying interval [a, b] puts x in the union. Conversely, an interval [a, b] containing x
with an exponent α > r certifies α at x, so r < α ≤ the supremum.
-/

open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f _ r
  ext x
  constructor
  · intro hx
    have hx' : r < sSup {s : ℝ≥0∞ | ∃ α : ℝ≥0, s = ↑α ∧ OMA.S_mo_357764.certifies f x α} := hx
    obtain ⟨s, ⟨α, rfl, a, b, ha, hab, hb, hxab, C, hC⟩, hrs⟩ := lt_sSup_iff.1 hx'
    exact Set.mem_iUnion₂.2 ⟨a, b, Set.mem_iUnion.2 ⟨⟨ha, hab, hb, α, C, hrs, hC⟩, hxab⟩⟩
  · intro hx
    obtain ⟨a, b, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨⟨ha, hab, hb, α, C, hrα, hC⟩, hxab⟩ := Set.mem_iUnion.1 hx
    exact hrα.trans_le (le_sSup ⟨α, rfl, a, b, ha, hab, hb, hxab, C, hC⟩)
