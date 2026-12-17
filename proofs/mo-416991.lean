import OMAStatements.S_mo_416991
import Mathlib

/-!
Evaluate at the unit to recover the multiplier.
Conversely left multiplication has inverse given by the inverse element.
-/

open OMA.S_mo_416991 in
theorem OMA.solution : type_of% @OMA.S_mo_416991.main := by
  intro B R G U m e i r l ha hl hr hi hj he hm c d _ _
  constructor
  · rintro ⟨F, hF, hn, hc, _⟩
    refine ⟨fun t u => F t u (e t), ?_, ?_⟩
    · intro s t f u
      rw [hn, he]
    · intro t u v
      rw [← hF, hl, ← hc, hr]
  · rintro ⟨h, hn, hc⟩
    refine ⟨fun t u x => m t (h t u) x, fun t u x y => (ha _ _ _ _).symm, ?_, ?_, ?_⟩
    · intro s t f u x
      rw [hm, hn]
    · intro t u v x
      dsimp only
      rw [← ha, hc, ha]
    · intro t u
      exact ⟨m t (i t (h t u)), fun x => by rw [← ha, hi, hl],
        fun x => by dsimp only; rw [← ha, hj, hl]⟩
