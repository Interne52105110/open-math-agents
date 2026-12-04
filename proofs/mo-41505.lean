import OMAStatements.S_mo_41505
import Mathlib

/-!
The cube map is a polynomial, hence smooth; it is strictly increasing, hence injective, so it is
left cancellable; its derivative at `0` is `3 * 0 ^ 2 = 0`, and derivatives are unique, so no
nonzero derivative exists at `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_41505.main := by
  intro f
  have h0 : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  refine ⟨contDiff_id.pow 3, ?_, h0, ?_⟩
  · intro g h hgh
    funext x
    exact (Odd.strictMono_pow (⟨1, rfl⟩ : Odd 3)).injective (congrFun hgh x)
  · intro hall
    obtain ⟨c, hc, hd⟩ := hall 0
    exact hc (hd.unique h0)
