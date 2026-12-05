import OMAStatements.S_mo_83728
import Mathlib

/-!
The product of signed norms equals `σ * absNorm (I₁ * I₂ * I₃)` with `σ = s₁ * s₂ * s₃ = ±1`.
Since the norm is nonnegative, the product is `1` only if `σ = 1` and the norm is `1`.
An integral ideal of norm `1` is the whole ring, so the product ideal is `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83728.main := by
  intro R K _ _ _ _ _ _ _ I₁ I₂ I₃ s₁ s₂ s₃
  have hprod : (((s₁ : ℤ) : ℚ) * FractionalIdeal.absNorm I₁) *
      (((s₂ : ℤ) : ℚ) * FractionalIdeal.absNorm I₂) *
      (((s₃ : ℤ) : ℚ) * FractionalIdeal.absNorm I₃) =
      (((s₁ * s₂ * s₃ : ℤˣ) : ℤ) : ℚ) * FractionalIdeal.absNorm (I₁ * I₂ * I₃) := by
    rw [map_mul, map_mul]
    push_cast
    ring
  rw [hprod]
  have hN := FractionalIdeal.absNorm_nonneg (I₁ * I₂ * I₃)
  constructor
  · rintro ⟨hle, h⟩
    rcases Int.units_eq_one_or (s₁ * s₂ * s₃) with hs | hs
    · rw [hs, Units.val_one, Int.cast_one, one_mul] at h
      obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
      rw [← hJ, FractionalIdeal.coeIdeal_absNorm] at h
      have hJ1 : Ideal.absNorm J = 1 := by exact_mod_cast h
      rw [Ideal.absNorm_eq_one_iff] at hJ1
      refine ⟨?_, hs⟩
      rw [← hJ, hJ1, FractionalIdeal.coeIdeal_top]
    · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
      linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨le_rfl, by simp⟩
