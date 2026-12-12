import OMAStatements.S_mo_207853
import Mathlib

/-!
Conjugate symmetry gives the reverse adjoint identity. The resulting
energy is a sum of squares, so vanishing forces both operators to vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207853.main := by
  intro H _ _ d δ h lap
  have g (x y : H) : inner ℂ (δ x) y = inner ℂ x (d y) := by
    rw [← inner_conj_symm, ← h, inner_conj_symm]
  have e (x : H) : (inner ℂ (lap x) x).re = ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 := by
    change (inner ℂ (d (δ x) + δ (d x)) x).re = _
    rw [inner_add_left, h, g (d x), Complex.add_re]
    exact congrArg₂ (· + ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (δ x))
      (inner_self_eq_norm_sq (𝕜 := ℂ) (d x))
  refine ⟨?_, fun x => ⟨e x, by rw [e]; positivity⟩, ?_⟩
  · intro x y
    change inner ℂ (d (δ x) + δ (d x)) y = inner ℂ x (d (δ y) + δ (d y))
    rw [inner_add_left, inner_add_right, h, g (d x), g x, h x]
  · intro x
    constructor
    · intro hx
      have he := e x
      rw [hx, inner_zero_left, Complex.zero_re] at he
      constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖δ x‖, sq_nonneg ‖d x‖]
    · rintro ⟨hd, hδ⟩
      simp [lap, hd, hδ]
