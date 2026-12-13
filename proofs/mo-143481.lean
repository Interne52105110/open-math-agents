import OMAStatements.S_mo_143481
import Mathlib

/-!
The range of the natural cast is hereditary. Induction puts each cast in every hereditary set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_143481.main := by
  refine ⟨⟨fun _ h => h.1, fun x hx S h => h.2 x (hx S h)⟩,
    fun S h _ hx => hx S h, ?_⟩
  intro r
  constructor
  · intro h
    apply h {x | ∃ n : ℕ, (n : ℝ) = x}
    refine ⟨⟨0, Nat.cast_zero⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, Nat.cast_succ n⟩
  · rintro ⟨n, rfl⟩ S h
    induction n with
    | zero => rw [Nat.cast_zero]; exact h.1
    | succ n ih => rw [Nat.cast_succ]; exact h.2 _ ih
