import OMAStatements.S_mo_96420
import Mathlib

/-!
Take `Q = [0, ∞]`, the extended nonnegative reals, with its usual order and semiring structure. It
is a complete linear order, hence completely distributive, and `0 = ⊥ ≠ 1`. A set with infimum `⊥`
is nonempty, so `⊤` is positive. If `a` and `b` are positive and `sInf S = ⊥`, pick `c, d ∈ S`
below `a` and `b`; the smaller of the two is below `a ⊓ b`. Addition commutes with infima and
multiplication with suprema in `[0, ∞]`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_96420.main := by
  refine ⟨ENNReal, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact ENNReal.bot_eq_zero.symm
  · exact zero_ne_one
  · intro S hS
    have hne : S.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      rw [sInf_empty] at hS
      exact top_ne_bot hS
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, hb, le_top⟩
  · intro a b ha hb S hS
    obtain ⟨c, hc, hca⟩ := ha S hS
    obtain ⟨d, hd, hdb⟩ := hb S hS
    rcases le_total c d with h | h
    · exact ⟨c, hc, le_inf hca (h.trans hdb)⟩
    · exact ⟨d, hd, le_inf (h.trans hca) hdb⟩
  · intro a S
    exact ⟨ENNReal.add_sInf, ENNReal.mul_sSup⟩
