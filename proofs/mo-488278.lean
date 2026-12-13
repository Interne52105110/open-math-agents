import OMAStatements.S_mo_488278
import Mathlib

/-!
Conjugation fixes a map exactly when its values commute with the conjugator.
Cancellation also shows that conjugation preserves the kernel.
-/

open OMA.S_mo_488278 in
theorem OMA.solution : type_of% @OMA.S_mo_488278.main := by
  intro π G _ _ g a b ρ
  have fix : conjAct g ρ = ρ ↔ g ∈ Subgroup.centralizer (ρ.range : Set G) := by
    constructor
    · intro h
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨x, rfl⟩
      have e : g * ρ x * g⁻¹ = ρ x := DFunLike.congr_fun h x
      exact (mul_inv_eq_iff_eq_mul.mp e).symm
    · intro h
      rw [Subgroup.mem_centralizer_iff] at h
      ext x
      change g * ρ x * g⁻¹ = ρ x
      exact mul_inv_eq_iff_eq_mul.mpr (h _ ⟨x, rfl⟩).symm
  refine ⟨?_, ?_, fix, ?_, ?_⟩
  · ext x
    change 1 * ρ x * 1⁻¹ = ρ x
    simp
  · ext x
    change a * b * ρ x * (a * b)⁻¹ = a * (b * ρ x * b⁻¹) * a⁻¹
    group
  · intro h
    apply fix.mpr
    rw [Subgroup.mem_centralizer_iff]
    exact fun x _ => Subgroup.mem_center_iff.mp h x
  · ext x
    change g * ρ x * g⁻¹ = 1 ↔ ρ x = 1
    rw [mul_inv_eq_iff_eq_mul, one_mul, mul_eq_left]
