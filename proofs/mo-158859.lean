import OMAStatements.S_mo_158859
import Mathlib

/-!
The natural filtration is increasing, which gives one inequality. For the other, the paths are
constant on `[t, t + δ]` for some `δ > 0`, so every `X s` with `t < s ≤ t + δ` generates the same
σ-algebra as `X t`; hence the σ-algebra at time `t + δ` is contained in the one at time `t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_158859.main := by
  intro Ω E _ X hX t ht
  obtain ⟨δ, hδ, hδX⟩ := hX t ht
  unfold OMA.S_mo_158859.natural
  apply le_antisymm
  · refine le_iInf₂ fun u hu => ?_
    refine iSup₂_le fun s hs => ?_
    exact le_iSup₂_of_le s ⟨hs.1, hs.2.trans hu.le⟩ le_rfl
  · refine (iInf₂_le (t + δ) (lt_add_of_pos_right t hδ)).trans ?_
    refine iSup₂_le fun s hs => ?_
    rcases le_or_gt s t with hst | hst
    · exact le_iSup₂_of_le s ⟨hs.1, hst⟩ le_rfl
    · have hXs : X s = X t := funext (hδX s hst.le hs.2)
      rw [hXs]
      exact le_iSup₂_of_le t ⟨ht, le_rfl⟩ le_rfl
