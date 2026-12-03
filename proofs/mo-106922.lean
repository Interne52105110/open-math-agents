import OMAStatements.S_mo_106922
import Mathlib

/-!
Take the constant coefficient `1`. The connection is then pointwise multiplication, which is
commutative, so the curvature vanishes. A parallel coframe `s` would satisfy `1 * 1 * s x = 0`
(test against the constant one-form `1`), contradicting that `s` vanishes nowhere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_106922.main := by
  refine ⟨fun _ => 1, contDiff_const, ?_, ?_⟩
  · intro U _ a b s _ _ _ x _
    simp only [OMA.S_mo_106922.connection]
    ring
  · rintro p ⟨U, _, hp, s, _, hne, h⟩
    have h1 := h (fun _ => 1) contDiffOn_const p hp
    simp only [OMA.S_mo_106922.connection, one_mul] at h1
    exact hne p hp h1
