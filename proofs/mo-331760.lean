import OMAStatements.S_mo_331760
import Mathlib

/-!
Take `P x = 2x` and `Q x = 2x - 1` for `x < 1/2`, `Q x = 2x` otherwise.
Each condition is then a direct computation on the given interval.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if x < 1 / 2 then 2 * x - 1 else 2 * x, ?_, ?_, ?_,
    Set.Ioo_infinite (by norm_num), ?_⟩
  · rintro x ⟨h0, _⟩
    exact ⟨by positivity, by ring⟩
  · rintro x ⟨h0, _⟩
    have hx : ¬ x < 1 / 2 := not_lt.mpr h0.le
    dsimp only
    rw [if_neg hx]
    exact ⟨by positivity, by ring, by nlinarith, rfl⟩
  · rintro x ⟨h0, h1⟩
    dsimp only
    rw [if_pos h1]
    exact ⟨ne_of_lt (by linarith), by ring, by nlinarith, ne_of_gt (by linarith)⟩
  · intro a ha b hb hab
    have hab' : a ^ 2 + 1 = b ^ 2 + 1 := hab
    nlinarith [ha.1, hb.1]
