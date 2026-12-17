import OMAStatements.S_mo_445379
import Mathlib

/-!
The difference of the xz and yw components vanishes on each patch.
Its pairing with alpha is one.
-/

open OMA.S_mo_445379 in
theorem OMA.solution : type_of% @OMA.S_mo_445379.main := by
  intro l h
  let b : Form := ⟨0,1,0,0,-1,0⟩
  have hz : ∀ s, period b s = 0 := by
    intro s
    induction s with
    | nil => rfl
    | cons c s ih =>
      have he : (fun p => value b (c.u p) (c.v p)) = fun _ => 0 := by
        funext p
        rw [c.cr]
        dsimp [value, b]
        ring
      rw [period, he, c.zero, ih, add_zero]
  have e := h b
  rw [hz] at e
  norm_num [cup, alpha, b] at e
