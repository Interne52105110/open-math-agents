import OMAStatements.S_mo_313306
import Mathlib

/-!
Take the invertible map d (x, y) = (x + y, x + 2 y). Its columns (1,1) and (1,2) have nonzero
entries, its range is the whole plane, so range d ⊓ axis = axis has dimension one, while the
cokernel of d has dimension zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let d : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod
      (LinearMap.fst ℚ ℚ ℚ + (2 : ℚ) • LinearMap.snd ℚ ℚ ℚ)
  have hd : ∀ x y : ℚ, d (x, y) = (x + y, x + 2 * y) := by
    intro x y
    simp [d]
  have hrange : LinearMap.range d = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨(2 * a - b, b - a), ?_⟩
    rw [hd]
    ext <;> ring
  have hplane : Module.finrank ℚ (ℚ × ℚ) = 2 := by simp
  have haxis : Module.finrank ℚ OMA.S_mo_313306.axis = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.snd ℚ ℚ ℚ)
    rw [Submodule.range_snd, finrank_top, Module.finrank_self, hplane] at h1
    show Module.finrank ℚ (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) = 1
    omega
  have h2 : Module.finrank ℚ (LinearMap.range d) = 2 := by
    rw [hrange, finrank_top, hplane]
  have hq : Module.finrank ℚ (OMA.S_mo_313306.Plane ⧸ LinearMap.range d) = 0 := by
    have h4 := (LinearMap.range d).finrank_quotient_add_finrank
    rw [h2, hplane] at h4
    exact (by omega : ∀ n : ℕ, n + 2 = 2 → n = 0) _ h4
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]; norm_num
  · rw [hd]; norm_num
  · rw [hd]; norm_num
  · rw [hd]; norm_num
  · rw [hrange, top_inf_eq, haxis]
    norm_num
  · rw [haxis]
    exact lt_of_eq_of_lt hq Nat.zero_lt_one
