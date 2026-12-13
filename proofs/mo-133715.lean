import OMAStatements.S_mo_133715
import Mathlib

/-!
A nonempty closed boundary attains the maximum of the peak function. The empty boundary fails at the peak.
-/

theorem OMA.solution : type_of% @OMA.S_mo_133715.main := by
  intro X _ _ A F x hF hb
  rintro ⟨f, hf, hx, hp⟩
  have h := hb f hf x
  rw [hx, norm_one] at h
  rcases F.eq_empty_or_nonempty with he | hn
  · norm_num [he, Real.sSup_empty] at h
  obtain ⟨y, hy, hm⟩ := hF.isCompact.exists_isMaxOn hn f.continuous.norm.continuousOn
  have hle : (1 : ℝ) ≤ ‖f y‖ := h.trans (csSup_le (hn.image _) (by
    rintro _ ⟨z, hz, rfl⟩
    exact hm hz))
  have he : y = x := Classical.byContradiction fun hne => (hp y hne).not_ge hle
  exact he ▸ hy
