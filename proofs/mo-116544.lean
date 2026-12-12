import OMAStatements.S_mo_116544
import Mathlib

/-!
By induction `φ n (2 ^ n)` (using `φ 1 2` and the homomorphism law); functionality then gives
`φ x y ↔ y = 2 ^ x`, and monotonicity follows from monotonicity of `2 ^ x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_116544.main := by
  intro φ h0 h1 hf hh
  have hp : ∀ n : ℕ, φ n (2 ^ n) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      have := hh k 1 (2 ^ k) 2 ih h1
      rwa [← pow_succ] at this
  have hiff : ∀ x y : ℕ, φ x y ↔ y = 2 ^ x := by
    intro x y
    constructor
    · intro hxy
      exact hf x y (2 ^ x) hxy (hp x)
    · rintro rfl
      exact hp x
  refine ⟨hiff, ?_⟩
  intro x₁ x₂ y₁ y₂ hx h₁ h₂
  rw [(hiff _ _).mp h₁, (hiff _ _).mp h₂]
  exact Nat.pow_le_pow_right (by norm_num) hx
